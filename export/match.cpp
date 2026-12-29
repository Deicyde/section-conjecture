// Match the expression DAG of a Lean signature manifest against a much
// larger lean4export stream. Output matched id pairs and declaration rows.
// Follow this with compare.py. For the solution use only the exact export
// authenticated by the caller. This is not a standalone kernel checker.
//
// c++ -std=c++17 -O3 match.cpp -lsimdjson -o match
#include <simdjson.h>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <string_view>
#include <unordered_map>
#include <stdexcept>
#include <utility>

using namespace std;
using simdjson::dom::element;
using Id = uint32_t;
static constexpr Id missing = numeric_limits<Id>::max();

static void check(bool ok, const char *msg) {
    if (!ok) throw runtime_error(msg);
}
static Id indexOf(element x) {
    uint64_t v = x.get_uint64().value();
    check(v < missing, "export index out of range");
    return Id(v);
}
static string_view textOf(element x) {
    return x.get_string().value();
}
static void add(string &key, Id x) {
    key.append(reinterpret_cast<const char*>(&x), sizeof x);
}

// ID 0 is reserved for the empty name and universe zero, but is an
// ordinary expression index. A missing child cannot occur in a key in
// the reference table. Comparison is exact, including when hashes collide.
struct Dictionary {
    unordered_map<string,Id> reference;
    unordered_map<Id,Id> matched;
    char kind;
    Id first, next;
    explicit Dictionary(char c) : kind(c), first(c == 'e' ? 0 : 1), next(first) {}
    void restart() { next = first; matched.clear(); }
    Id lookup(Id i) const {
        if (i < first) return 0;
        check(i < next, "forward reference");
        auto it = matched.find(i);
        return it == matched.end() ? missing : it->second;
    }
    void record(Id i, const string &key, bool build) {
        check(i == next++, "unexpected index order");
        if (build) {
            check(!key.empty(), "unresolved reference child");
            Id j = reference.try_emplace(key, i).first->second;
            if (j != i) cout << 'r' << kind << ' ' << i << ' ' << j << '\n';
            matched.emplace(i, j);
        } else if (!key.empty()) {
            auto pos = reference.find(key);
            if (pos != reference.end()) {
                matched.emplace(i, pos->second);
                cout << kind << ' ' << i << ' ' << pos->second << '\n';
            }
        }
    }
};

struct Reader {
    Dictionary n{'n'}, l{'l'}, e{'e'};
    simdjson::dom::parser parser;
    string key;
    bool build = true;
    void reset() { build = false; n.restart(); l.restart(); e.restart(); }

    void name(Id i, string_view tag, element d) {
        auto pre = n.lookup(indexOf(d["pre"]));
        key.clear();
        if (pre != missing) {
            add(key, pre);
            if (tag == "str") {
                key += 'S';
                key += textOf(d["str"]);
            } else {
                check(tag == "num", "unknown name tag");
                key += 'N';
                auto v = d["i"].get_uint64().value();
                key.append(reinterpret_cast<const char*>(&v), sizeof v);
            }
        }
        n.record(i, key, build);
    }

    void level(Id i, string_view tag, element d) {
        key.assign(tag); key += ':';
        bool ok = true;
        if (tag == "succ" || tag == "param") {
            auto a = (tag == "succ" ? l : n).lookup(indexOf(d));
            ok = a != missing;
            add(key, a);
        } else {
            check(tag == "max" || tag == "imax", "unknown universe tag");
            auto arr = d.get_array().value();
            check(arr.size() == 2, "universe arity");
            for (auto x : arr) {
                auto a = l.lookup(indexOf(x));
                ok &= a != missing;
                add(key, a);
            }
        }
        if (!ok) key.clear();
        l.record(i, key, build);
    }

    // Compare de Bruijn syntax. Binding names, implicitness and let
    // nondependency metadata have no role in dependent kernel typing.
    void expr(Id i, string_view tag, element d) {
        key.assign(tag); key += ':';
        auto ref = [&](const Dictionary &table, element field) {
            Id a = table.lookup(indexOf(field));
            add(key, a);
            return a != missing;
        };
        bool ok = true;
        if (tag == "app") {
            ok = ref(e, d["fn"]) && ref(e, d["arg"]);
        } else if (tag == "const") {
            ok = ref(n, d["name"]);
            if (ok) {
                auto levels = d["us"].get_array().value();
                for (auto u : levels) ok &= ref(l, u);
            }
        } else if (tag == "lam" || tag == "forallE" || tag == "letE") {
            ok = ref(e, d["type"]) && ref(e, d["body"]);
            if (tag == "letE" && ok) ok = ref(e, d["value"]);
        } else if (tag == "sort") {
            ok = ref(l, d);
        } else if (tag == "bvar") {
            add(key, indexOf(d));
        } else if (tag == "proj") {
            ok = ref(n, d["typeName"]) && ref(e, d["struct"]);
            add(key, indexOf(d["idx"]));
        } else if (tag == "natVal" || tag == "strVal") {
            key += textOf(d);
        } else throw runtime_error("unknown expression tag");
        if (!ok) key.clear();
        e.record(i, key, build);
    }

    bool select(string_view tag, element d) const {
        if (tag == "inductive") {
            auto data = d.get_object().value();
            for (auto field : data) {
                auto group = field.value.get_array().value();
                for (auto member : group)
                    if (n.lookup(indexOf(member["name"])) != missing) return true;
            }
            return false;
        }
        check(tag == "def" || tag == "opaque" || tag == "thm" ||
              tag == "axiom" || tag == "quot", "unknown declaration");
        return n.lookup(indexOf(d["name"])) != missing;
    }

    void read(istream &in) {
        string line;
        check(bool(getline(in,line)), "expected header");
        cout << (build ? "base " : "input ") << line << '\n';
        uint64_t rows = 0;
        while (getline(in,line)) {
            ++rows;
            auto row = parser.parse(line).get_object().value();
            auto it = row.begin();
            check(it != row.end(), "empty object");
            auto [tag,d] = *it;
            if (row.size() == 1) {
                if (!build && select(tag, d)) cout << line << '\n';
                continue;
            }
            check(row.size() == 2, "unexpected row arity");
            ++it;
            auto [k,x] = *it;
            if (tag == "ie" || tag == "il" || tag == "in") {
                swap(tag, k);
                swap(d, x);
            }
            if (k == "ie") expr(indexOf(x), tag, d);
            else if (k == "il") level(indexOf(x), tag, d);
            else if (k == "in") name(indexOf(x), tag, d);
            else throw runtime_error("unknown index type");
            if (rows % 100000000 == 0)
                cerr << rows << " rows, matched " << e.matched.size() << " expressions\n";
        }
        check(in.eof() && !in.bad(), "incomplete stream");
        cerr << "Read " << rows << " records. Matched " << n.matched.size()
             << " names, " << l.matched.size() << " universe levels, "
             << e.matched.size() << " expressions.\n";
        cout << "end " << n.next-1 << ' ' << l.next-1 << ' ' << e.next << '\n';
        cout.flush();
        check(bool(cout), "output error");
    }
};

int main(int argc, char **argv) {
    try {
        check(argc == 2, "usage: match manifest.ndjson < solution.ndjson > matches");
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        ifstream ref(argv[1]);
        Reader r;
        r.read(ref);
        r.reset();
        r.read(cin);
    } catch (const exception &err) {
        cerr << err.what() << '\n';
        return 1;
    }
}
