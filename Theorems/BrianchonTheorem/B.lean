import Mathlib

/-!
# Brianchon's theorem — statement B (Gauss, blind formalizer)

Elementary coordinate phrasing. A point of the real projective plane is a nonzero
vector `x : Fin 3 → ℝ` (homogeneous coordinates; `x` and `c • x` are the same point).

## Mapping from the source quote to the Lean, one line each

* "a conic section" (non-degenerate): a symmetric `3 × 3` real matrix `M` with
  `M.det ≠ 0`; its points are the nonzero `x` with `x ⬝ᵥ M *ᵥ x = 0` (`OnConic`).
* "tangent line of a conic section" at a point `p` of the conic: the line
  `{x | p ⬝ᵥ M *ᵥ x = 0}` (`tangentLine`), i.e. `B(p, x) = 0` for the polar
  bilinear form `B(u, v) = uᵀ M v`.
* "six tangent lines": six points `p 0, …, p 5` on the conic, whose tangent lines
  `tangentLine M (p i)` are pairwise distinct (as sets of vectors).
* "hexagon P₁P₂P₃P₄P₅P₆ formed by" them: the vertex `P i` (Lean index `i` is the
  source's `P_{i+1}`) is a nonzero vector lying on both tangent lines `i` and `i + 1`
  (indices in `Fin 6`, so mod 6). Any such vector represents the unique intersection
  point, because consecutive tangent lines are distinct.
* "opposite vertices" `P₁P₄, P₂P₅, P₃P₆`: Lean pairs `(P 0, P 3)`, `(P 1, P 4)`,
  `(P 2, P 5)`. The conclusion first says each pair consists of two different
  projective points (`DistinctPts`), so the three diagonals are honest lines.
* "the line `XY`" contains `Z`: `Z = a • X + b • Y` for some reals `a, b` (`OnLine`).
* "intersect at a single point B": there is a nonzero `B` lying on all three diagonals.

Setting is the projective plane, so no parallel-line exceptions are needed.
-/

namespace TuriMath.BrianchonTheorem.B

open Matrix

/-- `x` is a point (nonzero homogeneous vector) of the conic `xᵀ M x = 0`. -/
def OnConic (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Prop :=
  x ≠ 0 ∧ x ⬝ᵥ (M *ᵥ x) = 0

/-- The tangent line to the conic `M` at its point `p`: all `x` with `pᵀ M x = 0`. -/
def tangentLine (M : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | p ⬝ᵥ (M *ᵥ x) = 0}

/-- `X` and `Y` are different points of the projective plane (not proportional). -/
def DistinctPts (X Y : Fin 3 → ℝ) : Prop :=
  ¬ ∃ c : ℝ, X = c • Y

/-- `Z` lies on the line through `X` and `Y`. -/
def OnLine (Z X Y : Fin 3 → ℝ) : Prop :=
  ∃ a b : ℝ, Z = a • X + b • Y

/-- **Brianchon's theorem.** For a hexagon formed by six pairwise distinct tangent lines
of a non-degenerate real projective conic, the opposite vertices are distinct and the
three diagonals `P₁P₄`, `P₂P₅`, `P₃P₆` pass through one common point. -/
def Statement : Prop :=
  ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.IsSymm → M.det ≠ 0 →
  ∀ (p : Fin 6 → Fin 3 → ℝ), (∀ i, OnConic M (p i)) →
  (∀ i j, i ≠ j → tangentLine M (p i) ≠ tangentLine M (p j)) →
  ∀ (P : Fin 6 → Fin 3 → ℝ), (∀ i, P i ≠ 0) →
  (∀ i, P i ∈ tangentLine M (p i) ∧ P i ∈ tangentLine M (p (i + 1))) →
  (DistinctPts (P 0) (P 3) ∧ DistinctPts (P 1) (P 4) ∧ DistinctPts (P 2) (P 5)) ∧
  ∃ Bpt : Fin 3 → ℝ, Bpt ≠ 0 ∧
    OnLine Bpt (P 0) (P 3) ∧ OnLine Bpt (P 1) (P 4) ∧ OnLine Bpt (P 2) (P 5)

/-! ## Sanity section

Concrete instance: the circle `x² + y² − z² = 0`, i.e. `M = diag(1, 1, −1)`, with six
rational points on it, in angular order:
`(1,0,1), (3,4,5), (0,1,1), (−4,3,5), (−5,−12,13), (8,−15,17)`.
The vertices (intersections of consecutive tangents, scaled to integers) are
`(2,1,2), (1,3,3), (−1,2,2), (−11,−3,7), (1,−21,19), (5,−3,5)`,
and the Brianchon point is `(59, 57, 257)`. -/

section Sanity

/-- The circle `x² + y² = z²`. -/
def Mc : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Six points on the circle. -/
def pc : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 1], ![3, 4, 5], ![0, 1, 1], ![-4, 3, 5], ![-5, -12, 13], ![8, -15, 17]]

/-- The six vertices of the circumscribed hexagon. -/
def Pc : Fin 6 → Fin 3 → ℝ :=
  ![![2, 1, 2], ![1, 3, 3], ![-1, 2, 2], ![-11, -3, 7], ![1, -21, 19], ![5, -3, 5]]

/-- Distinct tangent lines are detected by a point on one and off the other. -/
lemma tangentLine_ne_of_witness (M : Matrix (Fin 3) (Fin 3) ℝ) (p q x : Fin 3 → ℝ)
    (hx : p ⬝ᵥ (M *ᵥ x) = 0) (hx' : q ⬝ᵥ (M *ᵥ x) ≠ 0) :
    tangentLine M p ≠ tangentLine M q := by
  intro h
  have : x ∈ tangentLine M q := h ▸ hx
  exact hx' this

example : Mc.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mc]

example : Mc.det ≠ 0 := by
  simp [Mc, Matrix.det_fin_three]

/-- All six points lie on the circle. -/
example : ∀ i, OnConic Mc (pc i) := by
  intro i
  fin_cases i <;>
    refine ⟨fun h => by simpa [pc] using congrFun h 2, ?_⟩ <;>
    simp [pc, Mc, dotProduct, Fin.sum_univ_three, mulVec] <;> norm_num

/-- The six tangent lines are pairwise distinct. Witness for the pair `(i, j)`: the
tangency point `pᵢ` itself, which is on its own tangent line but not on line `j`
(for instance `pⱼ = (3,4,5)`, `pᵢ = (1,0,1)`: `3·1 + 4·0 − 5·1 = −2 ≠ 0`). -/
example : ∀ i j, i ≠ j → tangentLine Mc (pc i) ≠ tangentLine Mc (pc j) := by
  intro i j hij
  apply tangentLine_ne_of_witness Mc (pc i) (pc j) (pc i)
  · fin_cases i <;> simp [pc, Mc, dotProduct, Fin.sum_univ_three, mulVec] <;> norm_num
  · fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp [pc, Mc, dotProduct, Fin.sum_univ_three, mulVec] <;> norm_num)

/-- The vertices are nonzero. -/
example : ∀ i, Pc i ≠ 0 := by
  intro i h
  have := congrFun h 2
  fin_cases i <;> simp [Pc] at this

/-- Each vertex lies on its two tangent lines (so all hypotheses hold at once). -/
example : ∀ i, Pc i ∈ tangentLine Mc (pc i) ∧ Pc i ∈ tangentLine Mc (pc (i + 1)) := by
  intro i
  fin_cases i <;>
    simp [tangentLine, Pc, pc, Mc, dotProduct, Fin.sum_univ_three, mulVec] <;> norm_num

/-- Conclusion on this instance: opposite vertices are distinct ... -/
example : DistinctPts (Pc 0) (Pc 3) ∧ DistinctPts (Pc 1) (Pc 4) ∧
    DistinctPts (Pc 2) (Pc 5) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨c, hc⟩ <;>
  · have h0 := congrFun hc 0
    have h2 := congrFun hc 2
    simp [Pc] at h0 h2
    linarith

/-- ... and the diagonals meet at `(59, 57, 257)`:
`B = 90·P₁ + 11·P₄ = 54·P₂ + 5·P₅ = 66·P₃ + 25·P₆`. -/
example : OnLine ![59, 57, 257] (Pc 0) (Pc 3) ∧ OnLine ![59, 57, 257] (Pc 1) (Pc 4) ∧
    OnLine ![59, 57, 257] (Pc 2) (Pc 5) := by
  refine ⟨⟨90, 11, ?_⟩, ⟨54, 5, ?_⟩, ⟨66, 25, ?_⟩⟩ <;>
  · ext k; fin_cases k <;> simp [Pc] <;> norm_num

/-- `OnLine` is not trivial: `(0,0,1)` is not on the diagonal `P₁P₄` of this hexagon. -/
example : ¬ OnLine ![0, 0, 1] (Pc 0) (Pc 3) := by
  rintro ⟨a, b, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Pc] at h0 h1 h2
  linarith

/-- `DistinctPts` is not trivial: a point is not distinct from a multiple of itself. -/
example : ¬ DistinctPts (Pc 0) ((2 : ℝ) • Pc 0) := by
  intro h; exact h ⟨1 / 2, by ext k; fin_cases k <;> simp [Pc]⟩

end Sanity

end TuriMath.BrianchonTheorem.B
