#!/usr/bin/env bash
# Check HKMM on a source snapshot without changing either project's pins.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
rev=f1a4f6f3fec10ca084a8f417ee8c572bb08e495f
work="$root/.lake/hkmm-$rev"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
mkdir -p "$work"
if [[ $# == 0 ]]; then
    repo="$work/source.git"
    if [[ ! -d "$repo" ]]; then git init -q --bare "$repo"; fi
    if ! git -C "$repo" cat-file -e "$rev^{commit}" 2>/dev/null; then
        git -C "$repo" fetch --depth=1 https://github.com/or4nge19/pseudo-riemannian.git "$rev"
    fi
else
    repo=$1
fi
git -C "$repo" archive "$rev" PseudoRiemannian LICENSE NOTICE | tar -xf - -C "$work"
cd "$root"
lake build PhysicalMemory.Geometry.HKMM.Manifold
# All packages are exactly those of the root project. Only local sources
# are compiled in this second Lake project.
cp lean-toolchain lake-manifest.json "$work/"
sed '/^\[\[lean_lib\]\]/,$d' lakefile.toml > "$work/lakefile.toml"
for lib in PhysicalMemory PseudoRiemannian HKMM HKMMCheck; do
    printf '[[lean_lib]]\nname = "%s"\n\n' "$lib" >> "$work/lakefile.toml"
done
mkdir -p "$work/.lake/packages" "$work/PhysicalMemory/Geometry/HKMM"
for dep in "$root"/.lake/packages/*; do
    dest="$work/.lake/packages/${dep##*/}"
    if [[ ! -e "$dest" ]]; then ln -s "$(realpath "$dep")" "$dest"; fi
done
cp PhysicalMemory/Geometry/{Position,Separated,Web}.lean "$work/PhysicalMemory/Geometry/"
cp PhysicalMemory/Geometry/HKMM/{Clocks,Conformal,Generic,Interval,Local,Manifold,Quadratic,Regular}.lean \
    "$work/PhysicalMemory/Geometry/HKMM/"
cp upstream/{HKMM,HKMMCheck}.lean "$work/"

# The snapshot targets Lean 4.36. Adapt changed Mathlib names and simp
# results in the temporary copy. The pinned revision fixes the line numbers.
cd "$work/PseudoRiemannian/ToMathlib"
sed -i '1124d' Analysis/Calculus/ContDiff/Extension.lean
sed -i '913a\  by_cases h : l = n <;> simp [h, eq_comm]' Analysis/InnerProductSpace/Pseudo/MetricTrace.lean
sed -i '367d' Analysis/InnerProductSpace/Pseudo/Perturbation.lean
sed -i '6a public import Mathlib.Analysis.Calculus.TangentCone.Prod' Analysis/ODE/ParameterDependence.lean
sed -i 's/smulRightL 𝕜 F₁ F₂/smulRightL 𝕜 𝕜 𝕜 F₁ F₂/g' Geometry/Manifold/VectorBundle/Hom.lean

# CausalDisplacement only uses the two regularity lemmas of IndexForm.
# Keep their proofs and dependencies, omitting the unrelated index form
# development whose exterior algebra definitions now conflict with Mathlib.
index=Geometry/Manifold/PseudoRiemannian/IndexForm.lean
{
    head -n 8 "$index"
    echo 'public import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NormalCoordinates'
    echo 'public import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.ParallelTransport'
    sed -n '31,40p;52,103p;233,250p' "$index"
    printf '\nend CovariantDerivative\n'
} > "$index.new"
mv "$index.new" "$index"
cd "$work"
lake build HKMMCheck
