"""Prepare a module with genuine gln statement imports and the exact comparison."""
from pathlib import Path
from emit_direct import body, HERE


def transport():
    names = ("FixedValuationBridge.lean", "KahlerGenus.lean")
    imports = [
        line for name in names for line in (HERE / name).read_text().splitlines()
        if line.startswith("import ")
    ]
    yield "\n".join(dict.fromkeys(imports + ["import AnabelianGeometry.PadicSection.Statement"]))
    stop = "end SectionConjecture.Phase2"
    fixed = body(names[0]).split(stop, 2)
    assert len(fixed) == 3
    yield "set_option autoImplicit false\n\n" + stop.join(fixed[:2]).split(
        "set_option autoImplicit false", 1)[1].strip() + "\n" + stop
    yield body(names[1]).split("#print axioms", 1)[0].strip()
    yield body("GlnDirect.lean").strip()


if __name__ == "__main__":
    print("\n\n".join(transport()))
