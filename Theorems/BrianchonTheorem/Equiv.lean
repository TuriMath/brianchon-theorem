import Mathlib
import Theorems.BrianchonTheorem.A
import Theorems.BrianchonTheorem.B

/-!
# Brianchon's theorem: A ↔ B (Euler)

The dictionary between the two statements is built here, and each direction of the equivalence
uses the other statement as a hypothesis (no Mathlib/own proof of Brianchon is involved):

* a quadratic form `Q` on `ℝ³` ↔ a symmetric matrix `M` with `Q v = v ⬝ M v`
  (`Matrix.toQuadraticForm'` / `QuadraticForm.toMatrix'`); `polar Q v w = 2 * (v ⬝ M w)`;
* polar nondegenerate ↔ `det M ≠ 0`;
* projective points `ℙ ℝ V` ↔ nonzero vectors (`mk` / `rep`);
* tangent lines as sets of points ↔ as sets of vectors (zero vector is in every one);
* membership in `Subspace.span {a, b}` ↔ `∃ s t, v = s • a + t • b`;
* `a ≠ b` in `ℙ` ↔ `DistinctPts` of representatives.
-/

namespace TuriMath.BrianchonTheorem

open Matrix Projectivization
open scoped LinearAlgebra.Projectivization

abbrev V := A.V

/-- `Matrix.toQuadraticForm'` evaluates as `v ⬝ M v`. -/
lemma toForm_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : V) :
    Matrix.toQuadraticForm' M v = v ⬝ᵥ (M *ᵥ v) := by
  simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, mulVec]

/-- Every quadratic form on `ℝ³` is `v ⬝ M v` for its matrix. -/
lemma form_matrix (Q : QuadraticForm ℝ V) (v : V) :
    Q v = v ⬝ᵥ (Q.toMatrix' *ᵥ v) := by
  have h := QuadraticMap.associated_eq_self_apply ℝ Q v
  have h2 : (Q.associated : LinearMap.BilinForm ℝ V) = Matrix.toLinearMap₂' ℝ Q.toMatrix' := by
    simp [QuadraticForm.toMatrix']
  rw [← h]
  have := LinearMap.congr_fun₂ h2 v v
  rw [this, Matrix.toLinearMap₂'_apply']

lemma symm_dot {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (v w : V) :
    w ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← hM.eq, vecMul_transpose]
  simp [hM.eq, dotProduct_mulVec, dotProduct_comm]

lemma polar_eq {Q : QuadraticForm ℝ V} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v)) (v w : V) :
    QuadraticMap.polar Q v w = 2 * (v ⬝ᵥ (M *ᵥ w)) := by
  simp only [QuadraticMap.polar, hQ, mulVec_add, dotProduct_add, add_dotProduct]
  rw [symm_dot hM v w]; ring

lemma nondeg_iff {Q : QuadraticForm ℝ V} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v)) :
    (QuadraticMap.polarBilin Q).Nondegenerate ↔ M.det ≠ 0 := by
  have key : (QuadraticMap.polarBilin Q).Nondegenerate ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
    constructor
    · intro h x hx
      apply h.1 x
      intro y
      rw [QuadraticMap.polarBilin_apply_apply, polar_eq hM hQ, symm_dot hM, hx]; simp
    · intro h
      refine ⟨fun x hx => h x ?_, fun y hy => h y ?_⟩
      · have := hx (M *ᵥ x)
        rw [QuadraticMap.polarBilin_apply_apply, polar_eq hM hQ, symm_dot hM] at this
        have : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = 0 := by linarith
        exact dotProduct_self_eq_zero.mp this
      · have := hy (M *ᵥ y)
        rw [QuadraticMap.polarBilin_apply_apply, polar_eq hM hQ] at this
        have : (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = 0 := by linarith
        exact dotProduct_self_eq_zero.mp this
  rw [key, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro h ⟨v, hv, hv0⟩; exact hv (h v hv0)
  · intro h x hx; by_contra hne; exact h ⟨x, hne, hx⟩

/-- `x = y` in `ℙ` iff representatives are not "distinct points". -/
lemma mk_ne_iff {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) :
    mk ℝ u hu ≠ mk ℝ w hw ↔ B.DistinctPts u w := by
  rw [Ne, mk_eq_mk_iff', B.DistinctPts]
  constructor
  · intro h ⟨c, hc⟩; exact h ⟨c, hc.symm⟩
  · intro h ⟨c, hc⟩; exact h ⟨c, hc.symm⟩

/-- Membership in a projective line in terms of vectors. -/
lemma mem_line_iff {u w v : V} (hu : u ≠ 0) (hw : w ≠ 0) (hv : v ≠ 0) :
    mk ℝ v hv ∈ A.line (mk ℝ u hu) (mk ℝ w hw) ↔ B.OnLine v u w := by
  set N : Submodule ℝ V := Submodule.span ℝ {u, w} with hN
  have hu' : mk ℝ u hu ∈ N.projectivization := by
    rw [Submodule.mk_mem_projectivization_iff]; exact Submodule.subset_span (by simp)
  have hw' : mk ℝ w hw ∈ N.projectivization := by
    rw [Submodule.mk_mem_projectivization_iff]; exact Submodule.subset_span (by simp)
  have heq : A.line (mk ℝ u hu) (mk ℝ w hw) = N.projectivization := by
    apply le_antisymm
    · apply Subspace.span_le_subspace_iff.2
      intro x hx
      rcases hx with rfl | hx
      · exact hu'
      · rw [Set.mem_singleton_iff] at hx; subst hx; exact hw'
    · rw [← (OrderIso.le_iff_le Subspace.submodule), OrderIso.apply_symm_apply]
      apply Submodule.span_le.2
      intro x hx
      have hs : ∀ (y : V) (hy : y ≠ 0), mk ℝ y hy ∈ A.line (mk ℝ u hu) (mk ℝ w hw) →
          y ∈ Subspace.submodule (A.line (mk ℝ u hu) (mk ℝ w hw)) :=
        fun y hy h => (Subspace.mem_submodule_iff _ hy).2 h
      rcases hx with rfl | hx
      · exact hs _ hu (Subspace.subset_span _ (by simp))
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact hs _ hw (Subspace.subset_span _ (by simp))
  rw [heq, Submodule.mk_mem_projectivization_iff, hN, Submodule.mem_span_pair, B.OnLine]
  constructor
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩
  · rintro ⟨a, b, h⟩; exact ⟨a, b, h.symm⟩

/-- Tangent line membership via the matrix. -/
lemma mem_tl_iff {Q : QuadraticForm ℝ V} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v)) (p x : ℙ ℝ V) :
    x ∈ A.tangentLine Q p ↔ x.rep ∈ B.tangentLine M p.rep := by
  show QuadraticMap.polar Q p.rep x.rep = 0 ↔ p.rep ⬝ᵥ (M *ᵥ x.rep) = 0
  rw [polar_eq hM hQ]; simp

lemma mem_tl_mk {Q : QuadraticForm ℝ V} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v)) {u x : V} (hu : u ≠ 0) (hx : x ≠ 0) :
    mk ℝ x hx ∈ A.tangentLine Q (mk ℝ u hu) ↔ x ∈ B.tangentLine M u := by
  rw [A.mem_tangentLine_mk Q hu hx, polar_eq hM hQ]
  show _ ↔ u ⬝ᵥ (M *ᵥ x) = 0
  simp

lemma zero_mem_tl (M : Matrix (Fin 3) (Fin 3) ℝ) (u : V) : (0 : V) ∈ B.tangentLine M u := by
  show u ⬝ᵥ (M *ᵥ 0) = 0
  simp

/-- A.tangent lines (sets of points) equal ⇒ B.tangent lines (sets of vectors) equal. -/
lemma tl_eq_of_proj {Q : QuadraticForm ℝ V} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v)) {u w : V} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : A.tangentLine Q (mk ℝ u hu) = A.tangentLine Q (mk ℝ w hw)) :
    B.tangentLine M u = B.tangentLine M w := by
  ext x
  by_cases hx : x = 0
  · subst hx; exact ⟨fun _ => zero_mem_tl M w, fun _ => zero_mem_tl M u⟩
  · rw [← mem_tl_mk hM hQ hu hx, ← mem_tl_mk hM hQ hw hx, h]

/-- B.tangent lines equal ⇒ A.tangent lines equal. -/
lemma tl_eq_of_vec {Q : QuadraticForm ℝ V} {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm)
    (hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v)) {p q : ℙ ℝ V}
    (h : B.tangentLine M p.rep = B.tangentLine M q.rep) :
    A.tangentLine Q p = A.tangentLine Q q := by
  ext x
  rw [mem_tl_iff hM hQ, mem_tl_iff hM hQ, h]

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B
    intro hA M hs hd p hp hne P hP hPl
    have hQ := toForm_apply M
    set Q := Matrix.toQuadraticForm' M with hQdef
    have hnd : (QuadraticMap.polarBilin Q).Nondegenerate := (nondeg_iff hs hQ).2 hd
    obtain ⟨h0, h1, h2, X, hX0, hX1, hX2⟩ := hA Q hnd (fun i => mk ℝ (p i) (hp i).1)
      (fun i => by
        rw [A.mem_conic_mk Q (hp i).1, hQ]; exact (hp i).2)
      (fun i j hij h => hne i j hij (tl_eq_of_proj hs hQ (hp i).1 (hp j).1 h))
      (fun i => mk ℝ (P i) (hP i)) (fun i => by
        refine ⟨?_, ?_⟩
        · exact (mem_tl_mk hs hQ (hp i).1 (hP i)).2 (hPl i).1
        · exact (mem_tl_mk hs hQ (hp (i+1)).1 (hP i)).2 (hPl i).2)
    refine ⟨⟨(mk_ne_iff (hP 0) (hP 3)).1 h0, (mk_ne_iff (hP 1) (hP 4)).1 h1,
      (mk_ne_iff (hP 2) (hP 5)).1 h2⟩, X.rep, X.rep_ne_zero, ?_, ?_, ?_⟩
    · rw [← mem_line_iff (hP 0) (hP 3) X.rep_ne_zero, mk_rep]; exact hX0
    · rw [← mem_line_iff (hP 1) (hP 4) X.rep_ne_zero, mk_rep]; exact hX1
    · rw [← mem_line_iff (hP 2) (hP 5) X.rep_ne_zero, mk_rep]; exact hX2
  · -- B → A
    intro hB Q hnd p hp hne P hP
    set M := Q.toMatrix' with hMdef
    have hs : M.IsSymm := QuadraticForm.isSymm_toMatrix' Q
    have hQ : ∀ v, Q v = v ⬝ᵥ (M *ᵥ v) := form_matrix Q
    have hd : M.det ≠ 0 := (nondeg_iff hs hQ).1 hnd
    obtain ⟨⟨d0, d1, d2⟩, Bp, hB0, hl0, hl1, hl2⟩ := hB M hs hd (fun i => (p i).rep)
      (fun i => ⟨(p i).rep_ne_zero, by rw [← hQ]; exact hp i⟩)
      (fun i j hij h => hne hij (tl_eq_of_vec hs hQ h))
      (fun i => (P i).rep) (fun i => (P i).rep_ne_zero)
      (fun i => ⟨(mem_tl_iff hs hQ _ _).1 (hP i).1, (mem_tl_iff hs hQ _ _).1 (hP i).2⟩)
    have ne : ∀ a b : ℙ ℝ V, B.DistinctPts a.rep b.rep → a ≠ b := by
      intro a b h
      have := (mk_ne_iff a.rep_ne_zero b.rep_ne_zero).2 h
      rwa [mk_rep, mk_rep] at this
    have line : ∀ a b : ℙ ℝ V, B.OnLine Bp a.rep b.rep → mk ℝ Bp hB0 ∈ A.line a b := by
      intro a b h
      have := (mem_line_iff a.rep_ne_zero b.rep_ne_zero hB0).2 h
      rwa [mk_rep, mk_rep] at this
    exact ⟨ne _ _ d0, ne _ _ d1, ne _ _ d2, mk ℝ Bp hB0, line _ _ hl0, line _ _ hl1,
      line _ _ hl2⟩

end TuriMath.BrianchonTheorem
