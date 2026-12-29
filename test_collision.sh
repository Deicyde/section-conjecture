#!/bin/sh
# Run with the pinned Lean toolchain selected in the current checkout.
set -eu
d=$(cd "$(dirname "$0")" && pwd -P)
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$t"
cd "$t"
cat > TestSource.lean <<'EOF'
import Init
structure Shared where
  property : Prop
  proof : property

def Module.depth (n : Nat) := n + 1

theorem identityViaMatch (s : Shared) : s.property :=
  match s with | ⟨_, h⟩ => h

theorem GlnComparison.identityProof (P : Prop) (h : P) : P :=
  (show P ∧ Module.depth 0 = 1 from ⟨identityViaMatch ⟨P, h⟩, rfl⟩).1
EOF
cat > TestOther.lean <<'EOF'
import Init
def Module.depth := false
def Shared := Nat
EOF
cat > TestEnd.lean <<'EOF'
import TestOther
import TestTransport
theorem collisionTest (P : Prop) (h : P) : P ∧ Module.depth = false :=
  ⟨GlnComparison.identityProof P h, rfl⟩
#print axioms collisionTest
EOF
lean -j1 -o TestSource.olean TestSource.lean
lean -j1 -o TestOther.olean TestOther.lean
lean -j1 --run "$d/PackComparison.lean" test
lean -j1 TestEnd.lean > log
cat log
grep -q "'collisionTest' does not depend on any axioms" log
