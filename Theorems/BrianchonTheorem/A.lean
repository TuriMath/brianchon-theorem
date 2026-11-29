import Mathlib

/-!
# Brianchon's theorem: statement A (Noether, Formalizer A)

Setting: the real projective plane `ℙ ℝ (Fin 3 → ℝ)` (lines through the origin in ℝ³),
so no parallel-line exceptions arise. A conic is the zero set of a nondegenerate
quadratic form on ℝ³.
-/

namespace TuriMath.BrianchonTheorem.A

open Projectivization
open scoped LinearAlgebra.Projectivization

/-- The ambient vector space ℝ³; its projectivization is the real projective plane. -/
abbrev V := Fin 3 → ℝ

/-- The conic of `Q`: points `[v]` with `Q v = 0` (independent of the representative). -/
def conic (Q : QuadraticForm ℝ V) : Set (ℙ ℝ V) := {x | Q x.rep = 0}

/-- The tangent line to the conic of `Q` at the point `p`: all `[x]` with `B(p, x) = 0`,
where `B = QuadraticMap.polar Q` is the polar bilinear form (`B(p,x) = Q(p+x) - Q p - Q x`). -/
def tangentLine (Q : QuadraticForm ℝ V) (p : ℙ ℝ V) : Set (ℙ ℝ V) :=
  {x | QuadraticMap.polar Q p.rep x.rep = 0}

/-- The projective line through `a` and `b` (Mathlib's projective span of `{a, b}`). -/
noncomputable def line (a b : ℙ ℝ V) : Projectivization.Subspace ℝ V := Subspace.span {a, b}

/-- **Brianchon's theorem.**

Mapping from the source quote (indices shifted by one: source `Pₖ` is Lean `P (k-1)`):
* "a conic section" — `Q : QuadraticForm ℝ V` with nondegenerate polar form
  (`(QuadraticMap.polarBilin Q).Nondegenerate`); the conic is `conic Q`. Degenerate conics excluded.
* "six tangent lines of a conic section" — points of tangency `p : Fin 6 → ℙ ℝ V` with
  `p i ∈ conic Q`; the lines are `tangentLine Q (p i)`. Every tangent line is the tangent at
  some point of the conic, so indexing lines by their tangency points loses nothing.
* "six" (distinct) lines — `Pairwise (tangentLine Q (p i) ≠ tangentLine Q (p j))`, as sets of points.
* "hexagon P₁…P₆ formed by" the lines, taken in order — `P i` lies on tangent lines `i` and `i+1`
  (`Fin 6` arithmetic, so indices are mod 6). Two distinct lines meet in exactly one point, so
  this pins `P i` down; we quantify over any such `P`.
* "lines P₁P₄, P₂P₅, P₃P₆" — `line (P 0) (P 3)`, `line (P 1) (P 4)`, `line (P 2) (P 5)`. For
  these to be lines the endpoints must differ; this is part of the conclusion (`P 0 ≠ P 3 ∧ …`),
  not an added hypothesis, so a degenerate "line" through one point can't make it vacuous.
* "intersect at a single point B" — `∃ X, X ∈ line (P 0) (P 3) ∧ X ∈ line (P 1) (P 4) ∧
  X ∈ line (P 2) (P 5)`: the three lines are concurrent. -/
def Statement : Prop :=
  ∀ (Q : QuadraticForm ℝ V), (QuadraticMap.polarBilin Q).Nondegenerate →
  ∀ (p : Fin 6 → ℙ ℝ V), (∀ i, p i ∈ conic Q) →
  Pairwise (fun i j => tangentLine Q (p i) ≠ tangentLine Q (p j)) →
  ∀ (P : Fin 6 → ℙ ℝ V), (∀ i, P i ∈ tangentLine Q (p i) ∧ P i ∈ tangentLine Q (p (i + 1))) →
  P 0 ≠ P 3 ∧ P 1 ≠ P 4 ∧ P 2 ≠ P 5 ∧
  ∃ X : ℙ ℝ V, X ∈ line (P 0) (P 3) ∧ X ∈ line (P 1) (P 4) ∧ X ∈ line (P 2) (P 5)

/-! ## Sanity section

All hypotheses of `Statement` hold at once: the conic `x² + y² = z²`, tangency points
`(1-t², 2t, 1+t²)` for `t = 0,…,5`, and the six vertices (cross products of consecutive
tangent covectors). -/

section Sanity

/-- `Q(x) = x₀² + x₁² - x₂²`. -/
noncomputable def Q₀ : QuadraticForm ℝ V := QuadraticMap.weightedSumSquares ℝ ![(1 : ℝ), 1, -1]

lemma Q₀_apply (v : V) : Q₀ v = v 0 * v 0 + v 1 * v 1 - v 2 * v 2 := by
  simp [Q₀, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]; ring

lemma polar_Q₀ (v w : V) :
    QuadraticMap.polar Q₀ v w = 2 * (v 0 * w 0 + v 1 * w 1 - v 2 * w 2) := by
  simp only [QuadraticMap.polar, Q₀_apply, Pi.add_apply]; ring

lemma Q₀_nondeg : (QuadraticMap.polarBilin Q₀).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 := hx (Pi.single 0 1); have h1 := hx (Pi.single 1 1); have h2 := hx (Pi.single 2 1)
    simp [QuadraticMap.polarBilin_apply_apply, polar_Q₀] at h0 h1 h2
    funext i; fin_cases i <;> simp_all
  · have h0 := hy (Pi.single 0 1); have h1 := hy (Pi.single 1 1); have h2 := hy (Pi.single 2 1)
    simp [QuadraticMap.polarBilin_apply_apply, polar_Q₀] at h0 h1 h2
    funext i; fin_cases i <;> simp_all

/-- Conic membership only depends on the vector up to scaling. -/
lemma mem_conic_mk (Q : QuadraticForm ℝ V) {v : V} (hv : v ≠ 0) :
    mk ℝ v hv ∈ conic Q ↔ Q v = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  simp only [conic, Set.mem_ofPred_eq, ← ha, Units.smul_def, QuadraticMap.map_smul]
  simp [a.ne_zero]

/-- Tangent-line membership only depends on the vectors up to scaling. -/
lemma mem_tangentLine_mk (Q : QuadraticForm ℝ V) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk ℝ w hw ∈ tangentLine Q (mk ℝ v hv) ↔ QuadraticMap.polar Q v w = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep ℝ w hw
  simp only [tangentLine, Set.mem_ofPred_eq, ← ha, ← hb, Units.smul_def,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul]
  simp [a.ne_zero, b.ne_zero]

/-- Tangency points `(1-t², 2t, 1+t²)`, `t = 0,…,5`. -/
def pv : Fin 6 → V := ![![1, 0, 1], ![0, 2, 2], ![-3, 4, 5], ![-8, 6, 10], ![-15, 8, 17],
  ![-24, 10, 26]]

/-- Vertices: `Pv i` spans the meet of the tangents at `pv i` and `pv (i+1)`. -/
def Pv : Fin 6 → V := ![![1, 1, 1], ![-1, 3, 3], ![-5, 5, 7], ![-11, 7, 13], ![-19, 9, 21],
  ![-1, -5, -1]]

lemma pv_ne (i : Fin 6) : pv i ≠ 0 := by
  intro h; have := congrFun h 2; fin_cases i <;> simp [pv] at this

lemma Pv_ne (i : Fin 6) : Pv i ≠ 0 := by
  intro h; have := congrFun h 1; fin_cases i <;> simp [Pv] at this

example : ∃ (Q : QuadraticForm ℝ V) (p P : Fin 6 → ℙ ℝ V),
    (QuadraticMap.polarBilin Q).Nondegenerate ∧
    (∀ i, p i ∈ conic Q) ∧
    Pairwise (fun i j => tangentLine Q (p i) ≠ tangentLine Q (p j)) ∧
    (∀ i, P i ∈ tangentLine Q (p i) ∧ P i ∈ tangentLine Q (p (i + 1))) := by
  refine ⟨Q₀, fun i => mk ℝ (pv i) (pv_ne i), fun i => mk ℝ (Pv i) (Pv_ne i), Q₀_nondeg,
    fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
  · rw [mem_conic_mk, Q₀_apply]; fin_cases i <;> simp [pv] <;> norm_num
  · -- `p j` lies on its own tangent line but not on the tangent at `p i`.
    intro h
    have hj : mk ℝ (pv j) (pv_ne j) ∈ tangentLine Q₀ (mk ℝ (pv j) (pv_ne j)) := by
      rw [mem_tangentLine_mk, polar_Q₀]; fin_cases j <;> simp [pv] <;> norm_num
    rw [← h, mem_tangentLine_mk, polar_Q₀] at hj
    fin_cases i <;> fin_cases j <;> simp [pv] at hj hij <;> norm_num at hj
  · rw [mem_tangentLine_mk, mem_tangentLine_mk, polar_Q₀, polar_Q₀]
    fin_cases i <;> simp [pv, Pv] <;> norm_num

end Sanity

end TuriMath.BrianchonTheorem.A
