import Jsp000465.Defs
import Jsp000465.UpperBound
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Symplectic Generalized Quadrangle Lower Bounds `ex(n, F) = Ω(n^(4/3))` (`JSP-000465`)

Clean-room, completely self-contained construction of the symplectic generalized quadrangle `W(K)`
over any finite field `K` (on `V = Fin 4 → K` with standard alternating form `ω`), proving:
1. Exact vertex count `2(q+1)(q^2+1)` and edge count `(q+1)^2(q^2+1)` where `q = |K|`.
2. Girth `≥ 8` (`C4`-free and `C6`-free) over any field `K`.
3. `J`-freeness over any field `K` of characteristic `2` (`K = GaloisField 2 j`), via a
   self-contained `2 × 2` symmetric coordinate proof on disjoint totally isotropic 2-planes.
4. `K`-freeness over any field `K` of characteristic `≠ 2` (`K = ZMod p`, `p` odd prime), via
   the same `2 × 2` symmetric coordinate proof showing a nonzero homogeneous quadratic has at most
   2 projective roots.
5. Padding with isolated vertices via `pad_preserves_free` and Bertrand's postulate to obtain
   `(1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (exGraph n (familyGraph i) : ℝ)` for every
   `i : FamilyIdx` and every `n ≥ 2000`.
-/

namespace Erdos575

open SimpleGraph Finset

section SymplecticSpace

variable {K : Type*} [Field K]

/-- Standard nondegenerate alternating bilinear form on `Fin 4 → K`. -/
def ω (u v : Fin 4 → K) : K :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

lemma ω_self (u : Fin 4 → K) : ω u u = 0 := by
  unfold ω; ring

lemma ω_skew (u v : Fin 4 → K) : ω v u = -ω u v := by
  unfold ω; ring

lemma ω_add_left (u₁ u₂ v : Fin 4 → K) : ω (u₁ + u₂) v = ω u₁ v + ω u₂ v := by
  unfold ω; simp only [Pi.add_apply]; ring

lemma ω_add_right (u v₁ v₂ : Fin 4 → K) : ω u (v₁ + v₂) = ω u v₁ + ω u v₂ := by
  unfold ω; simp only [Pi.add_apply]; ring

lemma ω_smul_left (c : K) (u v : Fin 4 → K) : ω (c • u) v = c * ω u v := by
  unfold ω; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma ω_smul_right (c : K) (u v : Fin 4 → K) : ω u (c • v) = c * ω u v := by
  unfold ω; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma ω_zero_left (v : Fin 4 → K) : ω 0 v = 0 := by
  unfold ω; simp

lemma ω_zero_right (u : Fin 4 → K) : ω u 0 = 0 := by
  unfold ω; simp

lemma ω_sub_left (u₁ u₂ v : Fin 4 → K) : ω (u₁ - u₂) v = ω u₁ v - ω u₂ v := by
  unfold ω; simp only [Pi.sub_apply]; ring

lemma ω_sub_right (u v₁ v₂ : Fin 4 → K) : ω u (v₁ - v₂) = ω u v₁ - ω u v₂ := by
  unfold ω; simp only [Pi.sub_apply]; ring

lemma span_le_of_mem {v : Fin 4 → K} {M : Submodule K (Fin 4 → K)} (hv : v ∈ M) :
    Submodule.span K ({v} : Set (Fin 4 → K)) ≤ M :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)

lemma ω_nondeg {u : Fin 4 → K} (h : ∀ v, ω u v = 0) : u = 0 := by
  have h0 : ω u ![0, 1, 0, 0] = 0 := h _
  have h1 : ω u ![1, 0, 0, 0] = 0 := h _
  have h2 : ω u ![0, 0, 0, 1] = 0 := h _
  have h3 : ω u ![0, 0, 1, 0] = 0 := h _
  simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  ext i
  fin_cases i
  · simp; linear_combination h0
  · simp; linear_combination -h1
  · simp; linear_combination h2
  · simp; linear_combination -h3

/-- Symplectic orthogonal complement of a subspace `U ≤ (Fin 4 → K)`. -/
def perp (U : Submodule K (Fin 4 → K)) : Submodule K (Fin 4 → K) where
  carrier := {x | ∀ u ∈ U, ω u x = 0}
  zero_mem' u _ := ω_zero_right u
  add_mem' hx hy u hu := by rw [ω_add_right, hx u hu, hy u hu, add_zero]
  smul_mem' c x hx u hu := by rw [ω_smul_right, hx u hu, mul_zero]

lemma mem_perp {U : Submodule K (Fin 4 → K)} {x : Fin 4 → K} :
    x ∈ perp U ↔ ∀ u ∈ U, ω u x = 0 := Iff.rfl

lemma le_perp_perp (U : Submodule K (Fin 4 → K)) : U ≤ perp (perp U) := by
  intro u hu x hx
  rw [ω_skew, hx u hu, neg_zero]

lemma perp_antitone {U V : Submodule K (Fin 4 → K)} (h : U ≤ V) : perp V ≤ perp U :=
  fun _ hx u hu => hx u (h hu)

lemma perp_sup (U V : Submodule K (Fin 4 → K)) : perp (U ⊔ V) = perp U ⊓ perp V := by
  ext x
  simp only [mem_perp, Submodule.mem_inf]
  constructor
  · intro h
    exact ⟨fun u hu => h u (Submodule.mem_sup_left hu), fun v hv => h v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hU, hV⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [ω_add_left, hU u hu, hV v hv, add_zero]

/-- Linear map `Fin 4 → K →ₗ[K] Dual K (Fin 4 → K)` induced by `ω`. -/
def ωToDual : (Fin 4 → K) →ₗ[K] Module.Dual K (Fin 4 → K) where
  toFun x :=
    { toFun := fun u => ω u x
      map_add' := fun u₁ u₂ => ω_add_left u₁ u₂ x
      map_smul' := fun c u => by simp [ω_smul_left] }
  map_add' x y := LinearMap.ext fun u => ω_add_right u x y
  map_smul' c x := LinearMap.ext fun u => by simp [ω_smul_right]

lemma ωToDual_bijective : Function.Bijective (ωToDual (K := K)) := by
  have hinj : Function.Injective (ωToDual (K := K)) := by
    intro x y h
    have h0 : ∀ u, ω u (x - y) = 0 := by
      intro u
      have hu : ω u x = ω u y := LinearMap.congr_fun h u
      rw [ω_sub_right, hu, sub_self]
    have hxy : x - y = 0 := ω_nondeg (fun u => by rw [ω_skew, h0 u, neg_zero])
    exact sub_eq_zero.mp hxy
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  · exact hinj
  · rw [Subspace.dual_finrank_eq]

/-- Dimension formula `finrank (perp U) + finrank U = 4`. -/
lemma finrank_perp_add (U : Submodule K (Fin 4 → K)) :
    Module.finrank K (perp U) + Module.finrank K U = 4 := by
  let res : Module.Dual K (Fin 4 → K) →ₗ[K] Module.Dual K U := U.subtype.dualMap
  let Φ : (Fin 4 → K) →ₗ[K] Module.Dual K U := res.comp ωToDual
  have hker : LinearMap.ker Φ = perp U := by
    ext x
    simp only [LinearMap.mem_ker, Φ, res, LinearMap.comp_apply, LinearMap.dualMap_apply,
      LinearMap.ext_iff, LinearMap.zero_apply, mem_perp, Subtype.forall]
    rfl
  have hsurj : Function.Surjective Φ := by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    have hres_surj : Function.Surjective res := by
      intro φ
      let proj : (Fin 4 → K) →ₗ[K] U := U.projectionOnto W hW
      refine ⟨φ.comp proj, ?_⟩
      ext ⟨u, hu⟩
      change φ (U.projectionOnto W hW u) = φ ⟨u, hu⟩
      rw [Submodule.projectionOnto_apply_left hW ⟨u, hu⟩]
    exact hres_surj.comp ωToDual_bijective.2
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun] at hrk
  omega

lemma perp_perp (U : Submodule K (Fin 4 → K)) : perp (perp U) = U := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_perp_perp U)
  have h1 := finrank_perp_add U
  have h2 := finrank_perp_add (perp U)
  omega

lemma eq_perp_of_isotropic_two {M : Submodule K (Fin 4 → K)}
    (hdim : Module.finrank K M = 2) (hiso : M ≤ perp M) :
    perp M = M := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq hiso
  have h := finrank_perp_add M
  omega

/-- Points of `W(K)`: 1-dimensional subspaces of `Fin 4 → K`. -/
abbrev Pt (K : Type*) [Field K] := {P : Submodule K (Fin 4 → K) // Module.finrank K P = 1}

/-- Lines of `W(K)`: totally isotropic 2-dimensional subspaces of `Fin 4 → K`. -/
abbrev Line (K : Type*) [Field K] :=
  {M : Submodule K (Fin 4 → K) // Module.finrank K M = 2 ∧ M ≤ perp M}

/-- Bipartite incidence graph of the symplectic generalized quadrangle `W(K)`. -/
def WGraph (K : Type*) [Field K] : SimpleGraph (Pt K ⊕ Line K) where
  Adj u v := match u, v with
    | Sum.inl P, Sum.inr M => P.1 ≤ M.1
    | Sum.inr M, Sum.inl P => P.1 ≤ M.1
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> exact h⟩

lemma WGraph_color_proper : ∀ u v : Pt K ⊕ Line K, (WGraph K).Adj u v → u.isRight ≠ v.isRight := by
  intro u v h
  cases u <;> cases v <;> simp [WGraph] at h ⊢

lemma span_singleton_finrank {v : Fin 4 → K} (hv : v ≠ 0) :
    Module.finrank K (Submodule.span K ({v} : Set (Fin 4 → K))) = 1 :=
  finrank_span_singleton hv

lemma eq_span_of_mem_finrank_one {P : Submodule K (Fin 4 → K)} (hP : Module.finrank K P = 1)
    {v : Fin 4 → K} (hvP : v ∈ P) (hv : v ≠ 0) :
    Submodule.span K ({v} : Set (Fin 4 → K)) = P := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_singleton_le_iff_mem]; exact hvP
  · rw [finrank_span_singleton hv, hP]

lemma exists_nonzero_of_finrank_pos {U : Submodule K (Fin 4 → K)} (h : 0 < Module.finrank K U) :
    ∃ v ∈ U, v ≠ (0 : Fin 4 → K) := by
  have hne : U ≠ ⊥ := by
    intro hbot; subst hbot; simp at h
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hvU, hv0⟩

lemma finrank_sup_eq_two {P₁ P₂ : Pt K} (hne : P₁ ≠ P₂) :
    Module.finrank K ↥(P₁.1 ⊔ P₂.1) = 2 := by
  have hinf : P₁.1 ⊓ P₂.1 = ⊥ := by
    by_contra hne_bot
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have h1 := eq_span_of_mem_finrank_one P₁.2 hv.1 hv0
    have h2 := eq_span_of_mem_finrank_one P₂.2 hv.2 hv0
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₁.1 P₂.1
  rw [hinf, finrank_bot, P₁.2, P₂.2] at hsum
  omega

/-- Girth `≥ 6`: `WGraph K` is `C4`-free for every field `K`. -/
lemma WGraph_C4_free : ¬ ContainsSubgraph (WGraph K) C4 := by
  rintro ⟨f, hf⟩
  have e01 : (WGraph K).Adj (f 0) (f 1) := hf 0 1 (by decide)
  have e12 : (WGraph K).Adj (f 1) (f 2) := hf 1 2 (by decide)
  have e23 : (WGraph K).Adj (f 2) (f 3) := hf 2 3 (by decide)
  have e30 : (WGraph K).Adj (f 3) (f 0) := hf 3 0 (by decide)
  cases h0 : f 0 with
  | inl P₀ =>
    cases h1 : f 1 with
    | inl _ => rw [h0, h1] at e01; exact e01
    | inr M₁ =>
      cases h2 : f 2 with
      | inr _ => rw [h1, h2] at e12; exact e12
      | inl P₂ =>
        cases h3 : f 3 with
        | inl _ => rw [h2, h3] at e23; exact e23
        | inr M₃ =>
          rw [h0, h1] at e01; rw [h1, h2] at e12; rw [h2, h3] at e23; rw [h3, h0] at e30
          have hPne : P₀ ≠ P₂ := fun h => by
            have : (0 : Fin 4) = 2 := f.injective (by rw [h0, h2, h])
            omega
          have hMne : M₁ ≠ M₃ := fun h => by
            have : (1 : Fin 4) = 3 := f.injective (by rw [h1, h3, h])
            omega
          have hdim : Module.finrank K ↥(P₀.1 ⊔ P₂.1) = 2 := finrank_sup_eq_two hPne
          have h1eq : P₀.1 ⊔ P₂.1 = M₁.1 :=
            Submodule.eq_of_le_of_finrank_eq (sup_le e01 e12) (by rw [hdim, M₁.2.1])
          have h3eq : P₀.1 ⊔ P₂.1 = M₃.1 :=
            Submodule.eq_of_le_of_finrank_eq (sup_le e30 e23) (by rw [hdim, M₃.2.1])
          exact hMne (Subtype.ext (h1eq.symm.trans h3eq))
  | inr M₀ =>
    cases h1 : f 1 with
    | inr _ => rw [h0, h1] at e01; exact e01
    | inl P₁ =>
      cases h2 : f 2 with
      | inl _ => rw [h1, h2] at e12; exact e12
      | inr M₂ =>
        cases h3 : f 3 with
        | inr _ => rw [h2, h3] at e23; exact e23
        | inl P₃ =>
          rw [h0, h1] at e01; rw [h1, h2] at e12; rw [h2, h3] at e23; rw [h3, h0] at e30
          have hPne : P₁ ≠ P₃ := fun h => by
            have : (1 : Fin 4) = 3 := f.injective (by rw [h1, h3, h])
            omega
          have hMne : M₀ ≠ M₂ := fun h => by
            have : (0 : Fin 4) = 2 := f.injective (by rw [h0, h2, h])
            omega
          have hdim : Module.finrank K ↥(P₁.1 ⊔ P₃.1) = 2 := finrank_sup_eq_two hPne
          have h0eq : P₁.1 ⊔ P₃.1 = M₀.1 :=
            Submodule.eq_of_le_of_finrank_eq (sup_le e01 e30) (by rw [hdim, M₀.2.1])
          have h2eq : P₁.1 ⊔ P₃.1 = M₂.1 :=
            Submodule.eq_of_le_of_finrank_eq (sup_le e12 e23) (by rw [hdim, M₂.2.1])
          exact hMne (Subtype.ext (h0eq.symm.trans h2eq))

/-- Helper for `C6`-freeness: three distinct points `P₀, P₁, P₂` pairwise on lines `M₀, M₁, M₂`
force `M₀ = M₁`. -/
lemma three_pts_on_lines_eq {P₀ P₁ P₂ : Pt K} {M₀ M₁ M₂ : Line K}
    (hP01 : P₀ ≠ P₁) (hP12 : P₁ ≠ P₂)
    (h00 : P₀.1 ≤ M₀.1) (h10 : P₁.1 ≤ M₀.1)
    (h11 : P₁.1 ≤ M₁.1) (h21 : P₂.1 ≤ M₁.1)
    (h22 : P₂.1 ≤ M₂.1) (h02 : P₀.1 ≤ M₂.1) :
    M₀ = M₁ := by
  let W := P₀.1 ⊔ P₁.1 ⊔ P₂.1
  have hiso : W ≤ perp W := by
    rw [perp_sup, perp_sup]
    have hp00 : P₀.1 ≤ perp P₀.1 := h00.trans (M₀.2.2.trans (perp_antitone h00))
    have hp01 : P₀.1 ≤ perp P₁.1 := h00.trans (M₀.2.2.trans (perp_antitone h10))
    have hp02 : P₀.1 ≤ perp P₂.1 := h02.trans (M₂.2.2.trans (perp_antitone h22))
    have hp10 : P₁.1 ≤ perp P₀.1 := h10.trans (M₀.2.2.trans (perp_antitone h00))
    have hp11 : P₁.1 ≤ perp P₁.1 := h10.trans (M₀.2.2.trans (perp_antitone h10))
    have hp12 : P₁.1 ≤ perp P₂.1 := h11.trans (M₁.2.2.trans (perp_antitone h21))
    have hp20 : P₂.1 ≤ perp P₀.1 := h22.trans (M₂.2.2.trans (perp_antitone h02))
    have hp21 : P₂.1 ≤ perp P₁.1 := h21.trans (M₁.2.2.trans (perp_antitone h11))
    have hp22 : P₂.1 ≤ perp P₂.1 := h21.trans (M₁.2.2.trans (perp_antitone h21))
    exact sup_le (sup_le (le_inf (le_inf hp00 hp01) hp02) (le_inf (le_inf hp10 hp11) hp12))
      (le_inf (le_inf hp20 hp21) hp22)
  have hdim_le : Module.finrank K W ≤ 2 := by
    have h1 := Submodule.finrank_mono hiso
    have h2 := finrank_perp_add W
    omega
  have hM0_eq : M₀.1 = P₀.1 ⊔ P₁.1 :=
    (Submodule.eq_of_le_of_finrank_eq (sup_le h00 h10) (by rw [finrank_sup_eq_two hP01, M₀.2.1])).symm
  have hM1_eq : M₁.1 = P₁.1 ⊔ P₂.1 :=
    (Submodule.eq_of_le_of_finrank_eq (sup_le h11 h21) (by rw [finrank_sup_eq_two hP12, M₁.2.1])).symm
  have hM0W : M₀.1 ≤ W := by rw [hM0_eq]; exact le_sup_left
  have hM1W : M₁.1 ≤ W := by
    rw [hM1_eq]; exact sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have hWdim : Module.finrank K W = 2 := by
    have hge : 2 ≤ Module.finrank K W := by rw [← M₀.2.1]; exact Submodule.finrank_mono hM0W
    omega
  have h0W : M₀.1 = W := Submodule.eq_of_le_of_finrank_eq hM0W (by rw [M₀.2.1, hWdim])
  have h1W : M₁.1 = W := Submodule.eq_of_le_of_finrank_eq hM1W (by rw [M₁.2.1, hWdim])
  exact Subtype.ext (h0W.trans h1W.symm)

/-- Girth `≥ 8`: `WGraph K` is `C6`-free for every field `K`. -/
lemma WGraph_C6_free : ¬ ContainsSubgraph (WGraph K) C6 := by
  rintro ⟨f, hf⟩
  have e01 : (WGraph K).Adj (f 0) (f 1) := hf 0 1 (by decide)
  have e12 : (WGraph K).Adj (f 1) (f 2) := hf 1 2 (by decide)
  have e23 : (WGraph K).Adj (f 2) (f 3) := hf 2 3 (by decide)
  have e34 : (WGraph K).Adj (f 3) (f 4) := hf 3 4 (by decide)
  have e45 : (WGraph K).Adj (f 4) (f 5) := hf 4 5 (by decide)
  have e50 : (WGraph K).Adj (f 5) (f 0) := hf 5 0 (by decide)
  cases h0 : f 0 with
  | inl P₀ =>
    cases h1 : f 1 with
    | inl _ => rw [h0, h1] at e01; exact e01
    | inr M₀ =>
      cases h2 : f 2 with
      | inr _ => rw [h1, h2] at e12; exact e12
      | inl P₁ =>
        cases h3 : f 3 with
        | inl _ => rw [h2, h3] at e23; exact e23
        | inr M₁ =>
          cases h4 : f 4 with
          | inr _ => rw [h3, h4] at e34; exact e34
          | inl P₂ =>
            cases h5 : f 5 with
            | inl _ => rw [h4, h5] at e45; exact e45
            | inr M₂ =>
              rw [h0, h1] at e01; rw [h1, h2] at e12; rw [h2, h3] at e23
              rw [h3, h4] at e34; rw [h4, h5] at e45; rw [h5, h0] at e50
              have hP01 : P₀ ≠ P₁ := fun h => by
                have : (0 : Fin 6) = 2 := f.injective (by rw [h0, h2, h]); omega
              have hP12 : P₁ ≠ P₂ := fun h => by
                have : (2 : Fin 6) = 4 := f.injective (by rw [h2, h4, h]); omega
              have hM01 := three_pts_on_lines_eq hP01 hP12 e01 e12 e23 e34 e45 e50
              have : (1 : Fin 6) = 3 := f.injective (by rw [h1, h3, hM01]); omega
  | inr M₂ =>
    cases h1 : f 1 with
    | inr _ => rw [h0, h1] at e01; exact e01
    | inl P₀ =>
      cases h2 : f 2 with
      | inl _ => rw [h1, h2] at e12; exact e12
      | inr M₀ =>
        cases h3 : f 3 with
        | inr _ => rw [h2, h3] at e23; exact e23
        | inl P₁ =>
          cases h4 : f 4 with
          | inl _ => rw [h3, h4] at e34; exact e34
          | inr M₁ =>
            cases h5 : f 5 with
            | inr _ => rw [h4, h5] at e45; exact e45
            | inl P₂ =>
              rw [h0, h1] at e01; rw [h1, h2] at e12; rw [h2, h3] at e23
              rw [h3, h4] at e34; rw [h4, h5] at e45; rw [h5, h0] at e50
              have hP01 : P₀ ≠ P₁ := fun h => by
                have : (1 : Fin 6) = 3 := f.injective (by rw [h1, h3, h]); omega
              have hP12 : P₁ ≠ P₂ := fun h => by
                have : (3 : Fin 6) = 5 := f.injective (by rw [h3, h5, h]); omega
              have hM01 := three_pts_on_lines_eq hP01 hP12 e12 e23 e34 e45 e50 e01
              have : (2 : Fin 6) = 4 := f.injective (by rw [h2, h4, hM01]); omega

/-- No `J`-pattern on the point side `Pt K` (holds over EVERY field `K`). -/
lemma no_J_on_points {y z x₁ x₂ c₁ c₂ d₁ d₂ : Pt K}
    (hyz : y ≠ z) (hnrel_yz : ¬ y.1 ≤ perp z.1)
    (hx12 : x₁ ≠ x₂) (hrel_x12 : x₁.1 ≤ perp x₂.1)
    (hc12 : c₁ ≠ c₂) (hd12 : d₁ ≠ d₂)
    (hcy1 : c₁.1 ≤ perp y.1) (hcz1 : c₁.1 ≤ perp z.1) (hcx1 : x₁.1 ≤ perp c₁.1)
    (hcy2 : c₂.1 ≤ perp y.1) (hcz2 : c₂.1 ≤ perp z.1) (hcx2 : x₁.1 ≤ perp c₂.1)
    (hdy1 : d₁.1 ≤ perp y.1) (hdz1 : d₁.1 ≤ perp z.1) (hdx1 : x₂.1 ≤ perp d₁.1)
    (hdy2 : d₂.1 ≤ perp y.1) (hdz2 : d₂.1 ≤ perp z.1) (hdx2 : x₂.1 ≤ perp d₂.1) :
    False := by
  let U := y.1 ⊔ z.1
  have hUdim : Module.finrank K U = 2 := finrank_sup_eq_two hyz
  have hpUdim : Module.finrank K (perp U) = 2 := by have := finrank_perp_add U; omega
  have hc_eq : c₁.1 ⊔ c₂.1 = perp U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [perp_sup]; exact sup_le (le_inf hcy1 hcz1) (le_inf hcy2 hcz2)
    · rw [finrank_sup_eq_two hc12, hpUdim]
  have hd_eq : d₁.1 ⊔ d₂.1 = perp U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [perp_sup]; exact sup_le (le_inf hdy1 hdz1) (le_inf hdy2 hdz2)
    · rw [finrank_sup_eq_two hd12, hpUdim]
  have hx1U : x₁.1 ≤ U := by
    rw [← perp_perp U, ← hc_eq, perp_sup]; exact le_inf hcx1 hcx2
  have hx2U : x₂.1 ≤ U := by
    rw [← perp_perp U, ← hd_eq, perp_sup]; exact le_inf hdx1 hdx2
  -- `x₁ ⊔ x₂ = U`, and `x₁ ≤ perp x₁ ⊓ perp x₂ = perp U`, so `x₁ ≤ U ⊓ perp U`.
  have hx_eq : x₁.1 ⊔ x₂.1 = U :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hx1U hx2U) (by rw [finrank_sup_eq_two hx12, hUdim])
  have hx1_iso : x₁.1 ≤ perp x₁.1 := by
    obtain ⟨v, hv, hv0⟩ := exists_nonzero_of_finrank_pos (by omega : 0 < Module.finrank K x₁.1)
    have hsp := eq_span_of_mem_finrank_one x₁.2 hv hv0
    rw [← hsp]
    intro a ha b hb
    rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨β, rfl⟩
    rw [ω_smul_left, ω_smul_right, ω_self, mul_zero, mul_zero]
  have hx1_perpU : x₁.1 ≤ perp U := by
    rw [← hx_eq, perp_sup]; exact le_inf hx1_iso hrel_x12
  -- Show `U ⊓ perp U = ⊥` because `y ≰ perp z`.
  obtain ⟨u, hu, hu0⟩ := exists_nonzero_of_finrank_pos (by omega : 0 < Module.finrank K y.1)
  obtain ⟨v, hv, hv0⟩ := exists_nonzero_of_finrank_pos (by omega : 0 < Module.finrank K z.1)
  have hy_sp := eq_span_of_mem_finrank_one y.2 hu hu0
  have hz_sp := eq_span_of_mem_finrank_one z.2 hv hv0
  have hωuv : ω u v ≠ 0 := by
    intro h0
    apply hnrel_yz
    rw [← hy_sp, ← hz_sp]
    intro a ha b hb
    rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨β, rfl⟩
    rw [ω_smul_left, ω_smul_right, ω_skew, h0, neg_zero, mul_zero, mul_zero]
  obtain ⟨w, hw, hw0⟩ := exists_nonzero_of_finrank_pos (by omega : 0 < Module.finrank K x₁.1)
  have hwU : w ∈ U := hx1U hw
  have hwp : w ∈ perp U := hx1_perpU hw
  rcases Submodule.mem_sup.mp hwU with ⟨a, ha, b, hb, rfl⟩
  rw [← hy_sp] at ha; rw [← hz_sp] at hb
  rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
  rcases Submodule.mem_span_singleton.mp hb with ⟨β, rfl⟩
  have h1 : ω u (α • u + β • v) = 0 := hwp u (Submodule.mem_sup_left hu)
  have h2 : ω v (α • u + β • v) = 0 := hwp v (Submodule.mem_sup_right hv)
  rw [ω_add_right, ω_smul_right, ω_smul_right, ω_self, mul_zero, zero_add] at h1
  rw [ω_add_right, ω_smul_right, ω_smul_right, ω_self, mul_zero, add_zero, ω_skew] at h2
  have hβ : β = 0 := (mul_eq_zero.mp h1).resolve_right hωuv
  have hα : α = 0 := by
    have : α * -ω u v = 0 := h2
    exact (mul_eq_zero.mp this).resolve_right (neg_ne_zero.mpr hωuv)
  subst hα; subst hβ
  simp at hw0

/-! ### Self-contained `2 × 2` symmetric coordinates for disjoint lines `M₁, M₂` -/

/-- Given two disjoint lines `M₁, M₂ ∈ Line K` (`M₁ ⊓ M₂ = ⊥`), there exists a symplectic basis
`(e₁, e₂)` of `M₁` and `(f₁, f₂)` of `M₂` with `ω e_i f_j = δ_{ij}`. -/
lemma exists_symplectic_basis {M₁ M₂ : Line K} (hdisj : M₁.1 ⊓ M₂.1 = ⊥) :
    ∃ (e₁ e₂ f₁ f₂ : Fin 4 → K),
      e₁ ∈ M₁.1 ∧ e₂ ∈ M₁.1 ∧ f₁ ∈ M₂.1 ∧ f₂ ∈ M₂.1 ∧
      ω e₁ e₂ = 0 ∧ ω f₁ f₂ = 0 ∧
      ω e₁ f₁ = 1 ∧ ω e₁ f₂ = 0 ∧ ω e₂ f₁ = 0 ∧ ω e₂ f₂ = 1 ∧
      (∀ v : Fin 4 → K, v = (ω v f₁) • e₁ + (ω v f₂) • e₂ - (ω v e₁) • f₁ - (ω v e₂) • f₂) := by
  let b1 : Module.Basis (Fin 2) K M₁.1 := Module.finBasisOfFinrankEq K M₁.1 M₁.2.1
  let e₁ : Fin 4 → K := (b1 0).1
  let e₂ : Fin 4 → K := (b1 1).1
  have he₁ : e₁ ∈ M₁.1 := (b1 0).2
  have he₂ : e₂ ∈ M₁.1 := (b1 1).2
  have hωe : ω e₁ e₂ = 0 := M₁.2.2 he₂ e₁ he₁
  -- Map `θ : M₂ →ₗ[K] (Fin 2 → K)` sending `w ↦ ![ω e₁ w, ω e₂ w]`.
  let θ : M₂.1 →ₗ[K] (Fin 2 → K) :=
    { toFun := fun w => ![ω e₁ w.1, ω e₂ w.1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [ω_add_right]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [ω_smul_right] }
  have hθ_inj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw1 : ω e₁ w.1 = 0 := congrFun hw 0
    have hw2 : ω e₂ w.1 = 0 := congrFun hw 1
    have hwp : w.1 ∈ perp M₁.1 := by
      intro u hu
      have hrep := b1.sum_repr ⟨u, hu⟩
      have hu_eq : u = b1.repr ⟨u, hu⟩ 0 • e₁ + b1.repr ⟨u, hu⟩ 1 • e₂ := by
        rw [Fin.sum_univ_two] at hrep
        exact (congrArg Subtype.val hrep).symm
      rw [hu_eq, ω_add_left, ω_smul_left, ω_smul_left, hw1, hw2, mul_zero, mul_zero, add_zero]
    rw [eq_perp_of_isotropic_two M₁.2.1 M₁.2.2] at hwp
    have hmem : w.1 ∈ M₁.1 ⊓ M₂.1 := ⟨hwp, w.2⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hθ_surj : Function.Surjective θ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hθ_inj
    · rw [M₂.2.1, Module.finrank_fin_fun]
  obtain ⟨f₁s, hf₁s⟩ := hθ_surj ![1, 0]
  obtain ⟨f₂s, hf₂s⟩ := hθ_surj ![0, 1]
  let f₁ : Fin 4 → K := f₁s.1
  let f₂ : Fin 4 → K := f₂s.1
  have hω11 : ω e₁ f₁ = 1 := congrFun hf₁s 0
  have hω21 : ω e₂ f₁ = 0 := congrFun hf₁s 1
  have hω12 : ω e₁ f₂ = 0 := congrFun hf₂s 0
  have hω22 : ω e₂ f₂ = 1 := congrFun hf₂s 1
  have hωf : ω f₁ f₂ = 0 := M₂.2.2 f₂s.2 f₁ f₁s.2
  refine ⟨e₁, e₂, f₁, f₂, he₁, he₂, f₁s.2, f₂s.2, hωe, hωf, hω11, hω12, hω21, hω22, ?_⟩
  intro v
  let r := v - ((ω v f₁) • e₁ + (ω v f₂) • e₂ - (ω v e₁) • f₁ - (ω v e₂) • f₂)
  suffices hr : r = 0 by exact sub_eq_zero.mp hr
  -- Show `ω r e₁ = ω r e₂ = ω r f₁ = ω r f₂ = 0`, and that `span {e₁, e₂, f₁, f₂} = ⊤`!
  have hre1 : ω r e₁ = 0 := by
    simp only [r, ω_sub_left, ω_add_left, ω_smul_left, ω_self,
      ω_skew e₁ f₁, ω_skew e₁ f₂, ω_skew e₁ e₂, hωe, hω11, hω12]
    ring
  have hre2 : ω r e₂ = 0 := by
    simp only [r, ω_sub_left, ω_add_left, ω_smul_left, ω_self,
      ω_skew e₂ f₁, ω_skew e₂ f₂, hωe, hω21, hω22]
    ring
  have hrf1 : ω r f₁ = 0 := by
    simp only [r, ω_sub_left, ω_add_left, ω_smul_left, ω_self,
      ω_skew f₁ f₂, hωf, hω11, hω21]
    ring
  have hrf2 : ω r f₂ = 0 := by
    simp only [r, ω_sub_left, ω_add_left, ω_smul_left, ω_self,
      hωf, hω12, hω22]
    ring
  -- `M₁ ⊔ M₂ = ⊤` since `M₁ ⊓ M₂ = ⊥` and `finrank M₁ + finrank M₂ = 4`.
  have htop : M₁.1 ⊔ M₂.1 = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq M₁.1 M₂.1
    rw [hdisj, finrank_bot, M₁.2.1, M₂.2.1] at h
    rw [Module.finrank_fin_fun]; omega
  -- `r ∈ perp M₁ ⊓ perp M₂ = perp (M₁ ⊔ M₂) = perp ⊤ = ⊥`.
  have hrM1 : r ∈ perp M₁.1 := by
    intro u hu
    have hrep := b1.sum_repr ⟨u, hu⟩
    have hu_eq : u = b1.repr ⟨u, hu⟩ 0 • e₁ + b1.repr ⟨u, hu⟩ 1 • e₂ := by
      rw [Fin.sum_univ_two] at hrep
      exact (congrArg Subtype.val hrep).symm
    rw [hu_eq, ω_add_left, ω_smul_left, ω_smul_left, ω_skew r e₁, ω_skew r e₂, hre1, hre2]
    ring
  have hrM2 : r ∈ perp M₂.1 := by
    intro u hu
    -- `θ ⟨u, hu⟩ = ![ω e₁ u, ω e₂ u] = θ ((ω e₁ u) • f₁s + (ω e₂ u) • f₂s)`
    have hu_eq : u = ω e₁ u • f₁ + ω e₂ u • f₂ := by
      have hθ_eq : θ ⟨u, hu⟩ = θ (ω e₁ u • f₁s + ω e₂ u • f₂s) := by
        rw [map_add, map_smul, map_smul, hf₁s, hf₂s]
        ext i; fin_cases i <;> simp [θ]
      have := congrArg Subtype.val (hθ_inj hθ_eq)
      simpa [f₁, f₂] using this
    rw [hu_eq, ω_add_left, ω_smul_left, ω_smul_left, ω_skew r f₁, ω_skew r f₂, hrf1, hrf2]
    ring
  have hr_perp : r ∈ perp ⊤ := by rw [← htop, perp_sup]; exact ⟨hrM1, hrM2⟩
  exact ω_nondeg fun w => by rw [ω_skew, hr_perp w Submodule.mem_top, neg_zero]

/-- Coordinate characterization of a third line `M₃` disjoint from `M₁, M₂` and its common
`rel`-neighbors `N`. -/
lemma line_triad_quadratic {M₁ M₂ M₃ : Line K}
    (h12 : M₁.1 ⊓ M₂.1 = ⊥) (h13 : M₁.1 ⊓ M₃.1 = ⊥) (h23 : M₂.1 ⊓ M₃.1 = ⊥)
    {e₁ e₂ f₁ f₂ : Fin 4 → K}
    (he₁ : e₁ ∈ M₁.1) (he₂ : e₂ ∈ M₁.1) (hf₁ : f₁ ∈ M₂.1) (hf₂ : f₂ ∈ M₂.1)
    (hωe : ω e₁ e₂ = 0) (hωf : ω f₁ f₂ = 0)
    (h11 : ω e₁ f₁ = 1) (h12' : ω e₁ f₂ = 0) (h21 : ω e₂ f₁ = 0) (h22 : ω e₂ f₂ = 1)
    (hrep : ∀ v : Fin 4 → K, v = (ω v f₁) • e₁ + (ω v f₂) • e₂ - (ω v e₁) • f₁ - (ω v e₂) • f₂) :
    ∃ (a b c : K), a * c - b * b ≠ 0 ∧
      e₁ + a • f₁ + b • f₂ ∈ M₃.1 ∧
      e₂ + b • f₁ + c • f₂ ∈ M₃.1 ∧
      (∀ N : Line K,
        (N.1 ⊓ M₁.1 ≠ ⊥) → (N.1 ⊓ M₂.1 ≠ ⊥) → (N.1 ⊓ M₃.1 ≠ ⊥) →
        ∃ (s₁ s₂ : K), (s₁ ≠ 0 ∨ s₂ ≠ 0) ∧
          a * s₁ ^ 2 + 2 * b * s₁ * s₂ + c * s₂ ^ 2 = 0 ∧
          s₁ • e₁ + s₂ • e₂ ∈ N.1 ∧
          (a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂ ∈ N.1) := by
  -- Project `M₃ →ₗ[K] (Fin 2 → K)` via `v ↦ ![ω v f₁, ω v f₂]`; kernel is `M₃ ⊓ M₂ = ⊥`!
  let π₁ : M₃.1 →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v => ![ω v.1 f₁, ω v.1 f₂]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [ω_add_left]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [ω_smul_left] }
  have hπ₁_inj : Function.Injective π₁ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : ω v.1 f₁ = 0 := congrFun hv 0
    have hv2 : ω v.1 f₂ = 0 := congrFun hv 1
    have hvM2 : v.1 ∈ M₂.1 := by
      rw [hrep v.1, hv1, hv2, zero_smul, zero_smul, zero_add, zero_sub]
      exact M₂.1.sub_mem (M₂.1.neg_mem (M₂.1.smul_mem _ hf₁)) (M₂.1.smul_mem _ hf₂)
    have hmem : v.1 ∈ M₂.1 ⊓ M₃.1 := ⟨hvM2, v.2⟩
    rw [h23, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hπ₁_surj : Function.Surjective π₁ := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hπ₁_inj
    · rw [M₃.2.1, Module.finrank_fin_fun]
  obtain ⟨v₁, hv₁⟩ := hπ₁_surj ![1, 0]
  obtain ⟨v₂, hv₂⟩ := hπ₁_surj ![0, 1]
  let a := -ω v₁.1 e₁
  let b := -ω v₁.1 e₂
  let d := -ω v₂.1 e₁
  let c := -ω v₂.1 e₂
  have hv₁_eq : v₁.1 = e₁ + a • f₁ + b • f₂ := by
    have h0 : ω v₁.1 f₁ = 1 := congrFun hv₁ 0
    have h1 : ω v₁.1 f₂ = 0 := congrFun hv₁ 1
    have hr := hrep v₁.1
    rw [h0, h1, one_smul, zero_smul, add_zero] at hr
    calc v₁.1 = e₁ - ω v₁.1 e₁ • f₁ - ω v₁.1 e₂ • f₂ := hr
      _ = e₁ + a • f₁ + b • f₂ := by simp only [a, b, neg_smul, sub_eq_add_neg]
  have hv₂_eq : v₂.1 = e₂ + d • f₁ + c • f₂ := by
    have h0 : ω v₂.1 f₁ = 0 := congrFun hv₂ 0
    have h1 : ω v₂.1 f₂ = 1 := congrFun hv₂ 1
    have hr := hrep v₂.1
    rw [h0, h1, zero_smul, one_smul, zero_add] at hr
    calc v₂.1 = e₂ - ω v₂.1 e₁ • f₁ - ω v₂.1 e₂ • f₂ := hr
      _ = e₂ + d • f₁ + c • f₂ := by simp only [d, c, neg_smul, sub_eq_add_neg]
  have hdb : d = b := by
    have hiso : ω v₁.1 v₂.1 = 0 := M₃.2.2 v₂.2 v₁.1 v₁.2
    rw [hv₁_eq, hv₂_eq] at hiso
    simp only [ω_add_left, ω_add_right, ω_smul_left, ω_smul_right, ω_self,
      ω_skew e₂ f₁, ω_skew e₂ f₂, ω_skew f₁ f₂,
      hωe, hωf, h11, h12', h21, h22] at hiso
    linear_combination hiso
  rw [hdb] at hv₂_eq
  have hdet : a * c - b * b ≠ 0 := by
    intro h0
    -- Construct a nonzero vector `x₁ • v₁ + x₂ • v₂ ∈ M₁ ⊓ M₃`!
    by_cases ha : a = 0
    · have hb : b = 0 := by
        have : b * b = 0 := by linear_combination -h0 + ha * c
        exact mul_self_eq_zero.mp this
      have hv1M1 : v₁.1 ∈ M₁.1 := by rw [hv₁_eq, ha, hb]; simpa using he₁
      have hmem : v₁.1 ∈ M₁.1 ⊓ M₃.1 := ⟨hv1M1, v₁.2⟩
      rw [h13, Submodule.mem_bot] at hmem
      have h10 : ω v₁.1 f₁ = 1 := congrFun hv₁ 0
      rw [hmem, ω_zero_left] at h10
      exact zero_ne_one h10
    · let w := (-b) • v₁.1 + a • v₂.1
      have hwM3 : w ∈ M₃.1 := M₃.1.add_mem (M₃.1.smul_mem _ v₁.2) (M₃.1.smul_mem _ v₂.2)
      have hw_eq : w = (-b) • e₁ + a • e₂ := by
        simp only [w, hv₁_eq, hv₂_eq, smul_add, smul_smul]
        have hf1c : (-b * a + a * b) = 0 := by ring
        have hf2c : (-b * b + a * c) = 0 := by linear_combination h0
        calc (-b) • e₁ + (-b * a) • f₁ + (-b * b) • f₂ +
              (a • e₂ + (a * b) • f₁ + (a * c) • f₂)
            = (-b) • e₁ + a • e₂ + (-b * a + a * b) • f₁ + (-b * b + a * c) • f₂ := by
                rw [add_smul, add_smul]; abel
          _ = (-b) • e₁ + a • e₂ := by rw [hf1c, hf2c, zero_smul, zero_smul, add_zero, add_zero]
      have hwM1 : w ∈ M₁.1 := by
        rw [hw_eq]; exact M₁.1.add_mem (M₁.1.smul_mem _ he₁) (M₁.1.smul_mem _ he₂)
      have hmem : w ∈ M₁.1 ⊓ M₃.1 := ⟨hwM1, hwM3⟩
      rw [h13, Submodule.mem_bot] at hmem
      have hωw : ω w f₂ = a := by
        rw [hw_eq, ω_add_left, ω_smul_left, ω_smul_left, h12', h22]; ring
      rw [hmem, ω_zero_left] at hωw
      exact ha hωw.symm
  refine ⟨a, b, c, hdet, hv₁_eq ▸ v₁.2, hv₂_eq ▸ v₂.2, ?_⟩
  intro N hN1 hN2 hN3
  obtain ⟨p₁, ⟨hp1N, hp1M1⟩, hp1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN1
  obtain ⟨p₂, ⟨hp2N, hp2M2⟩, hp2_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN2
  obtain ⟨p₃, ⟨hp3N, hp3M3⟩, hp3_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN3
  -- `K ∙ p₁ ⊔ K ∙ p₂ = N` since `p₁ ∈ M₁`, `p₂ ∈ M₂`, `M₁ ⊓ M₂ = ⊥`.
  let P₁ : Pt K := ⟨Submodule.span K {p₁}, finrank_span_singleton hp1_ne⟩
  let P₂ : Pt K := ⟨Submodule.span K {p₂}, finrank_span_singleton hp2_ne⟩
  have hP12 : P₁ ≠ P₂ := by
    intro h
    have hp1P2 : p₁ ∈ P₂.1 := by rw [← h]; exact Submodule.mem_span_singleton_self p₁
    rcases Submodule.mem_span_singleton.mp hp1P2 with ⟨r, hr⟩
    have hp1M2 : p₁ ∈ M₂.1 := by rw [← hr]; exact M₂.1.smul_mem r hp2M2
    have hmem : p₁ ∈ M₁.1 ⊓ M₂.1 := ⟨hp1M1, hp1M2⟩
    rw [h12, Submodule.mem_bot] at hmem
    exact hp1_ne hmem
  have hNeq : P₁.1 ⊔ P₂.1 = N.1 :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_le_of_mem hp1N)
              (span_le_of_mem hp2N))
      (by rw [finrank_sup_eq_two hP12, N.2.1])
  have hp3_sup : p₃ ∈ P₁.1 ⊔ P₂.1 := hNeq.symm ▸ hp3N
  rcases Submodule.mem_sup.mp hp3_sup with ⟨q₁, hq1, q₂, hq2, hq_sum⟩
  rcases Submodule.mem_span_singleton.mp hq1 with ⟨α, rfl⟩
  rcases Submodule.mem_span_singleton.mp hq2 with ⟨β, rfl⟩
  have hq1M1 : α • p₁ ∈ M₁.1 := M₁.1.smul_mem α hp1M1
  have hq2M2 : β • p₂ ∈ M₂.1 := M₂.1.smul_mem β hp2M2
  have hq1N : α • p₁ ∈ N.1 := N.1.smul_mem α hp1N
  have hq2N : β • p₂ ∈ N.1 := N.1.smul_mem β hp2N
  have hq1_ne : α • p₁ ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hq_sum
    have hmem : p₃ ∈ M₂.1 ⊓ M₃.1 := ⟨hq_sum ▸ hq2M2, hp3M3⟩
    rw [h23, Submodule.mem_bot] at hmem
    exact hp3_ne hmem
  -- Express `p₃` in the basis `{v₁, v₂}` of `M₃` using `π₁`.
  let s₁ := ω p₃ f₁
  let s₂ := ω p₃ f₂
  have hp3_coord : p₃ = s₁ • v₁.1 + s₂ • v₂.1 := by
    have hπ : π₁ ⟨p₃, hp3M3⟩ = π₁ (s₁ • v₁ + s₂ • v₂) := by
      rw [map_add, map_smul, map_smul, hv₁, hv₂]
      ext i; fin_cases i <;> simp [π₁, s₁, s₂]
    have := congrArg Subtype.val (hπ₁_inj hπ)
    simpa using this
  have hq1_eq : α • p₁ = s₁ • e₁ + s₂ • e₂ := by
    -- `α • p₁ - (s₁ • e₁ + s₂ • e₂) = (a*s₁ + b*s₂)•f₁ + (b*s₁ + c*s₂)•f₂ - β•p₂ ∈ M₁ ⊓ M₂ = ⊥`!
    have hdiff : α • p₁ - (s₁ • e₁ + s₂ • e₂) =
        ((a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂) - β • p₂ := by
      have hp3' : α • p₁ + β • p₂ = s₁ • (e₁ + a • f₁ + b • f₂) + s₂ • (e₂ + b • f₁ + c • f₂) := by
        rw [hq_sum, hp3_coord, hv₁_eq, hv₂_eq]
      have hrear : s₁ • (e₁ + a • f₁ + b • f₂) + s₂ • (e₂ + b • f₁ + c • f₂) =
          (s₁ • e₁ + s₂ • e₂) + ((a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂) := by
        simp only [smul_add, smul_smul, add_smul]
        have h1 : s₁ * a = a * s₁ := mul_comm _ _
        have h2 : s₂ * b = b * s₂ := mul_comm _ _
        have h3 : s₁ * b = b * s₁ := mul_comm _ _
        have h4 : s₂ * c = c * s₂ := mul_comm _ _
        rw [h1, h2, h3, h4]; abel
      rw [hrear] at hp3'
      exact sub_eq_sub_iff_add_eq_add.mpr (by
        rw [add_comm ((a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂)]
        exact hp3')
    have hL : α • p₁ - (s₁ • e₁ + s₂ • e₂) ∈ M₁.1 :=
      M₁.1.sub_mem hq1M1 (M₁.1.add_mem (M₁.1.smul_mem _ he₁) (M₁.1.smul_mem _ he₂))
    have hR : ((a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂) - β • p₂ ∈ M₂.1 :=
      M₂.1.sub_mem (M₂.1.add_mem (M₂.1.smul_mem _ hf₁) (M₂.1.smul_mem _ hf₂)) hq2M2
    have hmem : α • p₁ - (s₁ • e₁ + s₂ • e₂) ∈ M₁.1 ⊓ M₂.1 := ⟨hL, hdiff ▸ hR⟩
    rw [h12, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hq2_eq : β • p₂ = (a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂ := by
    have hp3' : α • p₁ + β • p₂ =
        (s₁ • e₁ + s₂ • e₂) + ((a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂) := by
      rw [hq_sum, hp3_coord, hv₁_eq, hv₂_eq]
      simp only [smul_add, smul_smul, add_smul]
      rw [mul_comm s₁ a, mul_comm s₂ b, mul_comm s₁ b, mul_comm s₂ c]; abel
    rw [hq1_eq] at hp3'
    exact add_left_cancel hp3'
  have hs_ne : s₁ ≠ 0 ∨ s₂ ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2, zero_smul, zero_smul, add_zero] at hq1_eq
    exact hq1_ne hq1_eq
  have hquad : a * s₁ ^ 2 + 2 * b * s₁ * s₂ + c * s₂ ^ 2 = 0 := by
    have h0 : ω (α • p₁) (β • p₂) = 0 := N.2.2 hq2N (α • p₁) hq1N
    rw [hq1_eq, hq2_eq] at h0
    simp only [ω_add_left, ω_add_right, ω_smul_left, ω_smul_right, h11, h12', h21, h22] at h0
    linear_combination h0
  exact ⟨s₁, s₂, hs_ne, hquad, hq1_eq ▸ hq1N, hq2_eq ▸ hq2N⟩

/-- Two common `rel`-neighbors `N ≠ N'` of `{M₁, M₂, M₃}` must give NON-PROPORTIONAL `(s₁, s₂)`. -/
lemma nonproportional_of_ne_lines {M₁ M₂ : Line K} (h12 : M₁.1 ⊓ M₂.1 = ⊥)
    {e₁ e₂ f₁ f₂ : Fin 4 → K}
    (he₁ : e₁ ∈ M₁.1) (he₂ : e₂ ∈ M₁.1) (hf₁ : f₁ ∈ M₂.1) (hf₂ : f₂ ∈ M₂.1)
    (h11 : ω e₁ f₁ = 1) (h12' : ω e₁ f₂ = 0) (h21 : ω e₂ f₁ = 0) (h22 : ω e₂ f₂ = 1)
    {a b c : K} (hdet : a * c - b * b ≠ 0)
    {N₁ N₂ : Line K} (hN : N₁ ≠ N₂)
    {s₁ s₂ t₁ t₂ : K} (hs : s₁ ≠ 0 ∨ s₂ ≠ 0) (ht : t₁ ≠ 0 ∨ t₂ ≠ 0)
    (hN1a : s₁ • e₁ + s₂ • e₂ ∈ N₁.1)
    (hN1b : (a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂ ∈ N₁.1)
    (hN2a : t₁ • e₁ + t₂ • e₂ ∈ N₂.1)
    (hN2b : (a * t₁ + b * t₂) • f₁ + (b * t₁ + c * t₂) • f₂ ∈ N₂.1) :
    s₁ * t₂ - s₂ * t₁ ≠ 0 := by
  intro hprop
  -- Find `r ≠ 0` such that `(t₁, t₂) = r • (s₁, s₂)`!
  obtain ⟨r, hr1, hr2⟩ : ∃ r : K, t₁ = r * s₁ ∧ t₂ = r * s₂ := by
    rcases hs with hs1 | hs2
    · refine ⟨t₁ / s₁, by field_simp, ?_⟩
      field_simp
      linear_combination hprop
    · refine ⟨t₂ / s₂, ?_, by field_simp⟩
      field_simp
      linear_combination -hprop
  -- Then `N₁` and `N₂` share BOTH nonzero basis vectors `p₁ ∈ M₁` and `p₂ ∈ M₂`, so `N₁ = N₂`!
  let p₁ := s₁ • e₁ + s₂ • e₂
  let p₂ := (a * s₁ + b * s₂) • f₁ + (b * s₁ + c * s₂) • f₂
  have hp1_ne : p₁ ≠ 0 := by
    intro h0
    have hω1 : ω p₁ f₁ = s₁ := by simp [p₁, ω_add_left, ω_smul_left, h11, h21]
    have hω2 : ω p₁ f₂ = s₂ := by simp [p₁, ω_add_left, ω_smul_left, h12', h22]
    rw [h0, ω_zero_left] at hω1 hω2
    rcases hs with h | h
    · exact h hω1.symm
    · exact h hω2.symm
  have hp2_ne : p₂ ≠ 0 := by
    intro h0
    have hω1 : ω e₁ p₂ = a * s₁ + b * s₂ := by simp [p₂, ω_add_right, ω_smul_right, h11, h12']
    have hω2 : ω e₂ p₂ = b * s₁ + c * s₂ := by simp [p₂, ω_add_right, ω_smul_right, h21, h22]
    rw [h0, ω_zero_right] at hω1 hω2
    have hdet_s1 : (a * c - b * b) * s₁ = 0 := by linear_combination -c * hω1 + b * hω2
    have hdet_s2 : (a * c - b * b) * s₂ = 0 := by linear_combination b * hω1 - a * hω2
    rcases hs with h | h
    · exact h ((mul_eq_zero.mp hdet_s1).resolve_left hdet)
    · exact h ((mul_eq_zero.mp hdet_s2).resolve_left hdet)
  have hr_ne : r ≠ 0 := by
    intro hr0; subst hr0; simp at hr1 hr2
    rcases ht with h | h
    · exact h hr1
    · exact h hr2
  have hp1_N2 : p₁ ∈ N₂.1 := by
    have : r • p₁ ∈ N₂.1 := by
      have heq : r • p₁ = t₁ • e₁ + t₂ • e₂ := by
        simp only [p₁, hr1, hr2, smul_add, smul_smul]
      exact heq ▸ hN2a
    have hinv := N₂.1.smul_mem r⁻¹ this
    rwa [inv_smul_smul₀ hr_ne] at hinv
  have hp2_N2 : p₂ ∈ N₂.1 := by
    have : r • p₂ ∈ N₂.1 := by
      have heq : r • p₂ = (a * t₁ + b * t₂) • f₁ + (b * t₁ + c * t₂) • f₂ := by
        simp only [p₂, hr1, hr2, smul_add, smul_smul]
        congr 1 <;> congr 1 <;> ring
      exact heq ▸ hN2b
    have hinv := N₂.1.smul_mem r⁻¹ this
    rwa [inv_smul_smul₀ hr_ne] at hinv
  let P₁ : Pt K := ⟨Submodule.span K {p₁}, finrank_span_singleton hp1_ne⟩
  let P₂ : Pt K := ⟨Submodule.span K {p₂}, finrank_span_singleton hp2_ne⟩
  have hP12 : P₁ ≠ P₂ := by
    intro h
    have hp1P2 : p₁ ∈ P₂.1 := by rw [← h]; exact Submodule.mem_span_singleton_self p₁
    rcases Submodule.mem_span_singleton.mp hp1P2 with ⟨α, hα⟩
    have hp1M1 : p₁ ∈ M₁.1 := M₁.1.add_mem (M₁.1.smul_mem _ he₁) (M₁.1.smul_mem _ he₂)
    have hp2M2 : p₂ ∈ M₂.1 := M₂.1.add_mem (M₂.1.smul_mem _ hf₁) (M₂.1.smul_mem _ hf₂)
    have hmem : p₁ ∈ M₁.1 ⊓ M₂.1 := ⟨hp1M1, hα ▸ M₂.1.smul_mem α hp2M2⟩
    rw [h12, Submodule.mem_bot] at hmem
    exact hp1_ne hmem
  have h1eq : P₁.1 ⊔ P₂.1 = N₁.1 :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_le_of_mem hN1a)
              (span_le_of_mem hN1b))
      (by rw [finrank_sup_eq_two hP12, N₁.2.1])
  have h2eq : P₁.1 ⊔ P₂.1 = N₂.1 :=
    Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_le_of_mem hp1_N2)
              (span_le_of_mem hp2_N2))
      (by rw [finrank_sup_eq_two hP12, N₂.2.1])
  exact hN (Subtype.ext (h1eq.symm.trans h2eq))

/-- Characteristic `2`: NO `J`-pattern on `Line K`! -/
lemma no_J_on_lines_char2 (h2 : (2 : K) = 0)
    {M₁ M₂ M₃ M₃' C₁ C₂ D₁ D₂ : Line K}
    (h12 : M₁.1 ⊓ M₂.1 = ⊥)
    (h13 : M₁.1 ⊓ M₃.1 = ⊥) (h23 : M₂.1 ⊓ M₃.1 = ⊥)
    (h13' : M₁.1 ⊓ M₃'.1 = ⊥) (h23' : M₂.1 ⊓ M₃'.1 = ⊥)
    (h33' : M₃ ≠ M₃') (hinter : M₃.1 ⊓ M₃'.1 ≠ ⊥)
    (hCne : C₁ ≠ C₂) (hDne : D₁ ≠ D₂)
    (hC1_1 : C₁.1 ⊓ M₁.1 ≠ ⊥) (hC1_2 : C₁.1 ⊓ M₂.1 ≠ ⊥) (hC1_3 : C₁.1 ⊓ M₃.1 ≠ ⊥)
    (hC2_1 : C₂.1 ⊓ M₁.1 ≠ ⊥) (hC2_2 : C₂.1 ⊓ M₂.1 ≠ ⊥) (hC2_3 : C₂.1 ⊓ M₃.1 ≠ ⊥)
    (hD1_1 : D₁.1 ⊓ M₁.1 ≠ ⊥) (hD1_2 : D₁.1 ⊓ M₂.1 ≠ ⊥) (hD1_3 : D₁.1 ⊓ M₃'.1 ≠ ⊥)
    (hD2_1 : D₂.1 ⊓ M₁.1 ≠ ⊥) (hD2_2 : D₂.1 ⊓ M₂.1 ≠ ⊥) (hD2_3 : D₂.1 ⊓ M₃'.1 ≠ ⊥) :
    False := by
  obtain ⟨e₁, e₂, f₁, f₂, he₁, he₂, hf₁, hf₂, hωe, hωf, h11, h12', h21, h22, hrep⟩ :=
    exists_symplectic_basis h12
  -- Extract `(a, b, c)` for `M₃` and prove `a = 0, c = 0`!
  have extract_diag_zero : ∀ {M : Line K} {N₁ N₂ : Line K},
      M₁.1 ⊓ M.1 = ⊥ → M₂.1 ⊓ M.1 = ⊥ → N₁ ≠ N₂ →
      N₁.1 ⊓ M₁.1 ≠ ⊥ → N₁.1 ⊓ M₂.1 ≠ ⊥ → N₁.1 ⊓ M.1 ≠ ⊥ →
      N₂.1 ⊓ M₁.1 ≠ ⊥ → N₂.1 ⊓ M₂.1 ≠ ⊥ → N₂.1 ⊓ M.1 ≠ ⊥ →
      ∃ b : K, b ≠ 0 ∧ e₁ + b • f₂ ∈ M.1 ∧ e₂ + b • f₁ ∈ M.1 := by
    intro M N₁ N₂ hM1 hM2 hNne hN11 hN12 hN1M hN21 hN22 hN2M
    obtain ⟨a, b, c, hdet, hv1, hv2, hN⟩ :=
      line_triad_quadratic h12 hM1 hM2 he₁ he₂ hf₁ hf₂ hωe hωf h11 h12' h21 h22 hrep
    obtain ⟨s₁, s₂, hs, hqs, hN1a, hN1b⟩ := hN N₁ hN11 hN12 hN1M
    obtain ⟨t₁, t₂, ht, hqt, hN2a, hN2b⟩ := hN N₂ hN21 hN22 hN2M
    have hnp := nonproportional_of_ne_lines h12 he₁ he₂ hf₁ hf₂ h11 h12' h21 h22 hdet hNne hs ht
      hN1a hN1b hN2a hN2b
    have hqs' : a * s₁ ^ 2 + c * s₂ ^ 2 = 0 := by linear_combination hqs - b * s₁ * s₂ * h2
    have hqt' : a * t₁ ^ 2 + c * t₂ ^ 2 = 0 := by linear_combination hqt - b * t₁ * t₂ * h2
    have hsq : (s₁ * t₂ - s₂ * t₁) ^ 2 = s₁ ^ 2 * t₂ ^ 2 - s₂ ^ 2 * t₁ ^ 2 := by
      linear_combination -(s₁ * t₂ * s₂ * t₁) * h2 + (s₂ ^ 2 * t₁ ^ 2) * h2
    have ha0 : a = 0 := by
      have hmul : a * (s₁ * t₂ - s₂ * t₁) ^ 2 = 0 := by
        rw [hsq]
        linear_combination t₂ ^ 2 * hqs' - s₂ ^ 2 * hqt'
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hnp)
    have hc0 : c = 0 := by
      have hmul : c * (s₁ * t₂ - s₂ * t₁) ^ 2 = 0 := by
        rw [hsq]
        linear_combination s₁ ^ 2 * hqt' - t₁ ^ 2 * hqs'
      exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hnp)
    subst ha0; subst hc0
    have hb0 : b ≠ 0 := by
      intro hb; subst hb; simp at hdet
    exact ⟨b, hb0, by simpa using hv1, by simpa using hv2⟩
  obtain ⟨b, hb0, hv1, hv2⟩ :=
    extract_diag_zero h13 h23 hCne hC1_1 hC1_2 hC1_3 hC2_1 hC2_2 hC2_3
  obtain ⟨b', hb'0, hv1', hv2'⟩ :=
    extract_diag_zero h13' h23' hDne hD1_1 hD1_2 hD1_3 hD2_1 hD2_2 hD2_3
  have hbb' : b ≠ b' := by
    intro h; subst h
    -- Both `M₃` and `M₃'` contain the two linearly independent vectors `e₁ + b•f₂` and `e₂ + b•f₁`!
    let w₁ := e₁ + b • f₂
    let w₂ := e₂ + b • f₁
    have hw1_ne : w₁ ≠ 0 := by
      intro h0; have hω : ω w₁ f₁ = 1 := by simp [w₁, ω_add_left, ω_smul_left, h11, hωf, ω_skew f₁ f₂]
      rw [h0, ω_zero_left] at hω; exact zero_ne_one hω
    have hw2_ne : w₂ ≠ 0 := by
      intro h0; have hω : ω w₂ f₂ = 1 := by simp [w₂, ω_add_left, ω_smul_left, h22, hωf]
      rw [h0, ω_zero_left] at hω; exact zero_ne_one hω
    let P₁ : Pt K := ⟨Submodule.span K {w₁}, finrank_span_singleton hw1_ne⟩
    let P₂ : Pt K := ⟨Submodule.span K {w₂}, finrank_span_singleton hw2_ne⟩
    have hP12 : P₁ ≠ P₂ := by
      intro hp
      have hm : w₁ ∈ P₂.1 := by rw [← hp]; exact Submodule.mem_span_singleton_self w₁
      rcases Submodule.mem_span_singleton.mp hm with ⟨α, hα⟩
      have hω1 : ω w₁ f₁ = 1 := by simp [w₁, ω_add_left, ω_smul_left, h11, hωf, ω_skew f₁ f₂]
      have hω2 : ω (α • w₂) f₁ = 0 := by simp [w₂, ω_add_left, ω_smul_left, h21, ω_self]
      rw [hα] at hω2; rw [hω2] at hω1; exact zero_ne_one hω1
    have hM3 : P₁.1 ⊔ P₂.1 = M₃.1 := Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_le_of_mem hv1)
              (span_le_of_mem hv2))
      (by rw [finrank_sup_eq_two hP12, M₃.2.1])
    have hM3' : P₁.1 ⊔ P₂.1 = M₃'.1 := Submodule.eq_of_le_of_finrank_eq
      (sup_le (span_le_of_mem hv1')
              (span_le_of_mem hv2'))
      (by rw [finrank_sup_eq_two hP12, M₃'.2.1])
    exact h33' (Subtype.ext (hM3.symm.trans hM3'))
  -- Now take any nonzero `v ∈ M₃ ⊓ M₃'`: its symplectic coordinates give `b * x = b' * x ⇒ x = 0`!
  obtain ⟨v, ⟨hvM3, hvM3'⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinter
  let x₁ := ω v f₁
  let x₂ := ω v f₂
  -- Since `v ∈ M₃`, `v - (x₁•(e₁ + b•f₂) + x₂•(e₂ + b•f₁)) ∈ M₂ ⊓ M₃ = ⊥`!
  have hv_M3_eq : v = x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁) := by
    have hdiff_M3 : v - (x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁)) ∈ M₃.1 :=
      M₃.1.sub_mem hvM3 (M₃.1.add_mem (M₃.1.smul_mem _ hv1) (M₃.1.smul_mem _ hv2))
    have hdiff_f1 : ω (v - (x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁))) f₁ = 0 := by
      simp only [ω_sub_left, ω_add_left, ω_smul_left,
        ω_self, ω_skew f₁ f₂, hωf, h11, h21, x₁]; ring
    have hdiff_f2 : ω (v - (x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁))) f₂ = 0 := by
      simp only [ω_sub_left, ω_add_left, ω_smul_left,
        ω_self, hωf, h12', h22, x₂]; ring
    have hdiff_M2 : v - (x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁)) ∈ M₂.1 := by
      rw [hrep (v - (x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁))), hdiff_f1, hdiff_f2,
          zero_smul, zero_smul, zero_add, zero_sub]
      exact M₂.1.sub_mem (M₂.1.neg_mem (M₂.1.smul_mem _ hf₁)) (M₂.1.smul_mem _ hf₂)
    have hmem : v - (x₁ • (e₁ + b • f₂) + x₂ • (e₂ + b • f₁)) ∈ M₂.1 ⊓ M₃.1 := ⟨hdiff_M2, hdiff_M3⟩
    rw [h23, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hv_M3'_eq : v = x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁) := by
    have hdiff_M3' : v - (x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁)) ∈ M₃'.1 :=
      M₃'.1.sub_mem hvM3' (M₃'.1.add_mem (M₃'.1.smul_mem _ hv1') (M₃'.1.smul_mem _ hv2'))
    have hdiff_f1 : ω (v - (x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁))) f₁ = 0 := by
      simp only [ω_sub_left, ω_add_left, ω_smul_left,
        ω_self, ω_skew f₁ f₂, hωf, h11, h21, x₁]; ring
    have hdiff_f2 : ω (v - (x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁))) f₂ = 0 := by
      simp only [ω_sub_left, ω_add_left, ω_smul_left,
        ω_self, hωf, h12', h22, x₂]; ring
    have hdiff_M2 : v - (x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁)) ∈ M₂.1 := by
      rw [hrep (v - (x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁))), hdiff_f1, hdiff_f2,
          zero_smul, zero_smul, zero_add, zero_sub]
      exact M₂.1.sub_mem (M₂.1.neg_mem (M₂.1.smul_mem _ hf₁)) (M₂.1.smul_mem _ hf₂)
    have hmem : v - (x₁ • (e₁ + b' • f₂) + x₂ • (e₂ + b' • f₁)) ∈ M₂.1 ⊓ M₃'.1 := ⟨hdiff_M2, hdiff_M3'⟩
    rw [h23', Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem
  have hωe1 : ω e₁ v = b * x₂ := by
    conv_lhs => rw [hv_M3_eq]
    simp only [ω_add_right, ω_smul_right, ω_self, hωe, h11, h12']; ring
  have hωe1' : ω e₁ v = b' * x₂ := by
    conv_lhs => rw [hv_M3'_eq]
    simp only [ω_add_right, ω_smul_right, ω_self, hωe, h11, h12']; ring
  have hωe2 : ω e₂ v = b * x₁ := by
    conv_lhs => rw [hv_M3_eq]
    simp only [ω_add_right, ω_smul_right, ω_self, ω_skew e₁ e₂, hωe, h21, h22]; ring
  have hωe2' : ω e₂ v = b' * x₁ := by
    conv_lhs => rw [hv_M3'_eq]
    simp only [ω_add_right, ω_smul_right, ω_self, ω_skew e₁ e₂, hωe, h21, h22]; ring
  have hx1 : x₁ = 0 := by
    have : (b - b') * x₁ = 0 := by linear_combination hωe2' - hωe2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hbb')
  have hx2 : x₂ = 0 := by
    have : (b - b') * x₂ = 0 := by linear_combination hωe1' - hωe1
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hbb')
  rw [hv_M3_eq, hx1, hx2, zero_smul, zero_smul, add_zero] at hv0
  exact hv0 rfl

/-- Characteristic `≠ 2`: NO `S3`-pattern on `Line K` (any 3 disjoint lines have at most 2
common `rel`-neighbors)! -/
lemma no_S3_on_lines_odd (h2 : (2 : K) ≠ 0)
    {M₁ M₂ M₃ N₁ N₂ N₃ : Line K}
    (h12 : M₁.1 ⊓ M₂.1 = ⊥) (h13 : M₁.1 ⊓ M₃.1 = ⊥) (h23 : M₂.1 ⊓ M₃.1 = ⊥)
    (hN12 : N₁ ≠ N₂) (hN13 : N₁ ≠ N₃) (hN23 : N₂ ≠ N₃)
    (h1_1 : N₁.1 ⊓ M₁.1 ≠ ⊥) (h1_2 : N₁.1 ⊓ M₂.1 ≠ ⊥) (h1_3 : N₁.1 ⊓ M₃.1 ≠ ⊥)
    (h2_1 : N₂.1 ⊓ M₁.1 ≠ ⊥) (h2_2 : N₂.1 ⊓ M₂.1 ≠ ⊥) (h2_3 : N₂.1 ⊓ M₃.1 ≠ ⊥)
    (h3_1 : N₃.1 ⊓ M₁.1 ≠ ⊥) (h3_2 : N₃.1 ⊓ M₂.1 ≠ ⊥) (h3_3 : N₃.1 ⊓ M₃.1 ≠ ⊥) :
    False := by
  obtain ⟨e₁, e₂, f₁, f₂, he₁, he₂, hf₁, hf₂, hωe, hωf, h11, h12', h21, h22, hrep⟩ :=
    exists_symplectic_basis h12
  obtain ⟨a, b, c, hdet, _, _, hN⟩ :=
    line_triad_quadratic h12 h13 h23 he₁ he₂ hf₁ hf₂ hωe hωf h11 h12' h21 h22 hrep
  obtain ⟨s₁, t₁, hst1, hq1, hN1a, hN1b⟩ := hN N₁ h1_1 h1_2 h1_3
  obtain ⟨s₂, t₂, hst2, hq2, hN2a, hN2b⟩ := hN N₂ h2_1 h2_2 h2_3
  obtain ⟨s₃, t₃, hst3, hq3, hN3a, hN3b⟩ := hN N₃ h3_1 h3_2 h3_3
  have hnp12 := nonproportional_of_ne_lines h12 he₁ he₂ hf₁ hf₂ h11 h12' h21 h22 hdet hN12 hst1 hst2
    hN1a hN1b hN2a hN2b
  have hnp13 := nonproportional_of_ne_lines h12 he₁ he₂ hf₁ hf₂ h11 h12' h21 h22 hdet hN13 hst1 hst3
    hN1a hN1b hN3a hN3b
  have hnp23 := nonproportional_of_ne_lines h12 he₁ he₂ hf₁ hf₂ h11 h12' h21 h22 hdet hN23 hst2 hst3
    hN2a hN2b hN3a hN3b
  -- Helper: if 2 ratios `r₁ ≠ r₂` satisfy `a*r^2 + 2*b*r + c = 0`, and `a = 0`, then `b = 0`, contradiction!
  have two_roots_a0 : ∀ (r₁ r₂ : K), r₁ ≠ r₂ →
      2 * b * r₁ + c = 0 → 2 * b * r₂ + c = 0 → a = 0 → False := by
    intro r₁ r₂ hr12 h1 h2' ha0
    have hmul : (2 * b) * (r₁ - r₂) = 0 := by linear_combination h1 - h2'
    have h2b : 2 * b = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr12)
    have hb0 : b = 0 := (mul_eq_zero.mp h2b).resolve_left h2
    subst ha0; subst hb0; simp at hdet
  -- Helper: if 3 distinct ratios `r₁, r₂, r₃` satisfy `a*r^2 + 2*b*r + c = 0`, contradiction!
  have three_roots : ∀ (r₁ r₂ r₃ : K), r₁ ≠ r₂ → r₁ ≠ r₃ → r₂ ≠ r₃ →
      a * r₁ ^ 2 + 2 * b * r₁ + c = 0 →
      a * r₂ ^ 2 + 2 * b * r₂ + c = 0 →
      a * r₃ ^ 2 + 2 * b * r₃ + c = 0 → False := by
    intro r₁ r₂ r₃ h12r h13r h23r hr1 hr2 hr3
    have hd12 : (a * (r₁ + r₂) + 2 * b) * (r₁ - r₂) = 0 := by linear_combination hr1 - hr2
    have hd13 : (a * (r₁ + r₃) + 2 * b) * (r₁ - r₃) = 0 := by linear_combination hr1 - hr3
    have e12 : a * (r₁ + r₂) + 2 * b = 0 := (mul_eq_zero.mp hd12).resolve_right (sub_ne_zero.mpr h12r)
    have e13 : a * (r₁ + r₃) + 2 * b = 0 := (mul_eq_zero.mp hd13).resolve_right (sub_ne_zero.mpr h13r)
    have ha_mul : a * (r₂ - r₃) = 0 := by linear_combination e12 - e13
    have ha0 : a = 0 := (mul_eq_zero.mp ha_mul).resolve_right (sub_ne_zero.mpr h23r)
    have h2b : 2 * b = 0 := by linear_combination e12 - ha0 * (r₁ + r₂)
    have hb0 : b = 0 := (mul_eq_zero.mp h2b).resolve_left h2
    subst ha0; subst hb0; simp at hdet
  -- Case split on whether any `t_i = 0`.
  have ratio_eq : ∀ {s t : K}, t ≠ 0 → a * s ^ 2 + 2 * b * s * t + c * t ^ 2 = 0 →
      a * (s / t) ^ 2 + 2 * b * (s / t) + c = 0 := by
    intro s t ht hq
    have : (a * (s / t) ^ 2 + 2 * b * (s / t) + c) * t ^ 2 = 0 := by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
      field_simp; linear_combination hq
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 ht)
  have ratio_ne : ∀ {s t s' t' : K}, t ≠ 0 → t' ≠ 0 → s * t' - t * s' ≠ 0 → s / t ≠ s' / t' := by
    intro s t s' t' ht ht' hnp heq
    apply hnp
    have hmul : s / t * (t * t') = s' / t' * (t * t') := congrArg (· * (t * t')) heq
    field_simp at hmul
    linear_combination hmul
  by_cases ht1 : t₁ = 0
  · subst ht1
    have hs1 : s₁ ≠ 0 := hst1.resolve_right (by simp)
    have ha0 : a = 0 := by
      have : a * s₁ ^ 2 = 0 := by linear_combination hq1
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hs1)
    have ht2 : t₂ ≠ 0 := fun h => by subst h; simp at hnp12
    have ht3 : t₃ ≠ 0 := fun h => by subst h; simp at hnp13
    have hr2 := ratio_eq ht2 hq2
    have hr3 := ratio_eq ht3 hq3
    rw [ha0, zero_mul, zero_add] at hr2 hr3
    exact two_roots_a0 (s₂ / t₂) (s₃ / t₃) (ratio_ne ht2 ht3 hnp23) hr2 hr3 ha0
  · by_cases ht2 : t₂ = 0
    · subst ht2
      have hs2 : s₂ ≠ 0 := hst2.resolve_right (by simp)
      have ha0 : a = 0 := by
        have : a * s₂ ^ 2 = 0 := by linear_combination hq2
        exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hs2)
      have ht3 : t₃ ≠ 0 := fun h => by subst h; simp at hnp23
      have hr1 := ratio_eq ht1 hq1
      have hr3 := ratio_eq ht3 hq3
      rw [ha0, zero_mul, zero_add] at hr1 hr3
      exact two_roots_a0 (s₁ / t₁) (s₃ / t₃) (ratio_ne ht1 ht3 hnp13) hr1 hr3 ha0
    · by_cases ht3 : t₃ = 0
      · subst ht3
        have hs3 : s₃ ≠ 0 := hst3.resolve_right (by simp)
        have ha0 : a = 0 := by
          have : a * s₃ ^ 2 = 0 := by linear_combination hq3
          exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hs3)
        have hr1 := ratio_eq ht1 hq1
        have hr2 := ratio_eq ht2 hq2
        rw [ha0, zero_mul, zero_add] at hr1 hr2
        exact two_roots_a0 (s₁ / t₁) (s₂ / t₂) (ratio_ne ht1 ht2 hnp12) hr1 hr2 ha0
      · exact three_roots (s₁ / t₁) (s₂ / t₂) (s₃ / t₃)
          (ratio_ne ht1 ht2 hnp12) (ratio_ne ht1 ht3 hnp13) (ratio_ne ht2 ht3 hnp23)
          (ratio_eq ht1 hq1) (ratio_eq ht2 hq2) (ratio_eq ht3 hq3)

/-! ### Connecting `WGraph K` to `familyGraph i` (`J`-free in char 2, `K`-free in char `≠ 2`) -/

def bIdx (i : Fin 3) : Fin 11 := ⟨i.val, by omega⟩
def cIdx (j : Fin 2) : Fin 11 := ⟨3 + j.val, by omega⟩
def sIdx (i : Fin 3) (j : Fin 2) : Fin 11 := ⟨5 + 3 * j.val + i.val, by omega⟩

lemma S2_adj_bs (i : Fin 3) (j : Fin 2) : S2.Adj (bIdx i) (sIdx i j) :=
  ⟨i, j, Or.inl ⟨rfl, rfl⟩⟩

lemma S2_adj_cs (i : Fin 3) (j : Fin 2) : S2.Adj (cIdx j) (sIdx i j) :=
  ⟨i, j, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

/-- Helper: in `WGraph K`, if `f : S2 → WGraph K` is injective and maps base `0` to `Sum.inl`,
then bases `0, 1, 2` and centers `3, 4` all lie in `Pt K`, bases are pairwise non-orthogonal,
and centers are orthogonal to all 3 bases. -/
lemma S2_bases_centers_disjoint_pt {f : Fin 11 ↪ Pt K ⊕ Line K}
    (hf : ∀ a b, S2.Adj a b → (WGraph K).Adj (f a) (f b))
    {P0 : Pt K} (h0 : f 0 = Sum.inl P0) :
    ∃ (P : Fin 3 → Pt K) (C : Fin 2 → Pt K),
      (∀ i : Fin 3, f (bIdx i) = Sum.inl (P i)) ∧
      (∀ j : Fin 2, f (cIdx j) = Sum.inl (C j)) ∧
      P 1 ≠ P 2 ∧ ¬ (P 1).1 ≤ perp (P 2).1 ∧
      C 0 ≠ C 1 ∧
      ∀ (i : Fin 3) (j : Fin 2), (C j).1 ≤ perp (P i).1 ∧ (P i).1 ≤ perp (C j).1 := by
  have hb0 : f (bIdx 0) = Sum.inl P0 := h0
  have hsub_inr : ∀ (i : Fin 3) (j : Fin 2), ∃ M : Line K, f (sIdx i j) = Sum.inr M := by
    have h05 : (WGraph K).Adj (f (bIdx 0)) (f (sIdx 0 0)) := hf _ _ (S2_adj_bs 0 0)
    have h53 : (WGraph K).Adj (f (sIdx 0 0)) (f (cIdx 0)) := (WGraph K).symm.symm _ _ (hf _ _ (S2_adj_cs 0 0))
    have h08 : (WGraph K).Adj (f (bIdx 0)) (f (sIdx 0 1)) := hf _ _ (S2_adj_bs 0 1)
    have h84 : (WGraph K).Adj (f (sIdx 0 1)) (f (cIdx 1)) := (WGraph K).symm.symm _ _ (hf _ _ (S2_adj_cs 0 1))
    have h5_r : (f (sIdx 0 0)).isRight = true := by
      have := WGraph_color_proper _ _ h05; rw [hb0] at this; cases h : f (sIdx 0 0) <;> simp [h] at this ⊢
    have h3_l : (f (cIdx 0)).isRight = false := by
      have := WGraph_color_proper _ _ h53; rw [h5_r] at this; cases h : f (cIdx 0) <;> simp [h] at this ⊢
    have h8_r : (f (sIdx 0 1)).isRight = true := by
      have := WGraph_color_proper _ _ h08; rw [hb0] at this; cases h : f (sIdx 0 1) <;> simp [h] at this ⊢
    have h4_l : (f (cIdx 1)).isRight = false := by
      have := WGraph_color_proper _ _ h84; rw [h8_r] at this; cases h : f (cIdx 1) <;> simp [h] at this ⊢
    intro i j
    have hadj : (WGraph K).Adj (f (cIdx j)) (f (sIdx i j)) := hf _ _ (S2_adj_cs i j)
    have hc : (f (cIdx j)).isRight = false := by fin_cases j; exact h3_l; exact h4_l
    have hcol := WGraph_color_proper _ _ hadj
    rw [hc] at hcol
    cases h : f (sIdx i j) with
    | inl _ => simp [h] at hcol
    | inr M => exact ⟨M, rfl⟩
  have hbase_inl : ∀ i : Fin 3, ∃ P : Pt K, f (bIdx i) = Sum.inl P := by
    intro i
    obtain ⟨M, hM⟩ := hsub_inr i 0
    have hadj : (WGraph K).Adj (f (bIdx i)) (f (sIdx i 0)) := hf _ _ (S2_adj_bs i 0)
    rw [hM] at hadj
    cases h : f (bIdx i) with
    | inl P => exact ⟨P, rfl⟩
    | inr _ => rw [h] at hadj; exact False.elim hadj
  have hctr_inl : ∀ j : Fin 2, ∃ C : Pt K, f (cIdx j) = Sum.inl C := by
    intro j
    obtain ⟨M, hM⟩ := hsub_inr 0 j
    have hadj : (WGraph K).Adj (f (cIdx j)) (f (sIdx 0 j)) := hf _ _ (S2_adj_cs 0 j)
    rw [hM] at hadj
    cases h : f (cIdx j) with
    | inl C => exact ⟨C, rfl⟩
    | inr _ => rw [h] at hadj; exact False.elim hadj
  let P : Fin 3 → Pt K := fun i => Classical.choose (hbase_inl i)
  let C : Fin 2 → Pt K := fun j => Classical.choose (hctr_inl j)
  have hPf : ∀ i : Fin 3, f (bIdx i) = Sum.inl (P i) := fun i => Classical.choose_spec (hbase_inl i)
  have hCf : ∀ j : Fin 2, f (cIdx j) = Sum.inl (C j) := fun j => Classical.choose_spec (hctr_inl j)
  have hP12 : P 1 ≠ P 2 := fun h => by
    have : bIdx 1 = bIdx 2 := f.injective (by rw [hPf 1, hPf 2, h])
    simp [bIdx] at this
  have hC01 : C 0 ≠ C 1 := fun h => by
    have : cIdx 0 = cIdx 1 := f.injective (by rw [hCf 0, hCf 1, h])
    simp [cIdx] at this
  have horth : ∀ (i : Fin 3) (j : Fin 2), (C j).1 ≤ perp (P i).1 ∧ (P i).1 ≤ perp (C j).1 := by
    intro i j
    obtain ⟨M, hM⟩ := hsub_inr i j
    have h1 : (WGraph K).Adj (f (bIdx i)) (f (sIdx i j)) := hf _ _ (S2_adj_bs i j)
    have h2 : (WGraph K).Adj (f (cIdx j)) (f (sIdx i j)) := hf _ _ (S2_adj_cs i j)
    rw [hPf i, hM] at h1
    rw [hCf j, hM] at h2
    exact ⟨h2.trans (M.2.2.trans (perp_antitone h1)), h1.trans (M.2.2.trans (perp_antitone h2))⟩
  have hnrel12 : ¬ (P 1).1 ≤ perp (P 2).1 := by
    intro h12
    let M : Line K := ⟨(P 1).1 ⊔ (P 2).1, finrank_sup_eq_two hP12, by
      rw [perp_sup]
      have hp11 : (P 1).1 ≤ perp (P 1).1 := by
        obtain ⟨M1, hM1⟩ := hsub_inr 1 0
        have ha : (P 1).1 ≤ M1.1 := by
          have := hf _ _ (S2_adj_bs 1 0); rwa [hPf 1, hM1] at this
        exact ha.trans (M1.2.2.trans (perp_antitone ha))
      have hp22 : (P 2).1 ≤ perp (P 2).1 := by
        obtain ⟨M2, hM2⟩ := hsub_inr 2 0
        have ha : (P 2).1 ≤ M2.1 := by
          have := hf _ _ (S2_adj_bs 2 0); rwa [hPf 2, hM2] at this
        exact ha.trans (M2.2.2.trans (perp_antitone ha))
      have hp21 : (P 2).1 ≤ perp (P 1).1 := (le_perp_perp _).trans (perp_antitone h12)
      exact sup_le (le_inf hp11 h12) (le_inf hp21 hp22)⟩
    obtain ⟨M1, hM1⟩ := hsub_inr 1 0
    obtain ⟨M2, hM2⟩ := hsub_inr 2 0
    have hP1M1 : (P 1).1 ≤ M1.1 := by have := hf _ _ (S2_adj_bs 1 0); rwa [hPf 1, hM1] at this
    have hC0M1 : (C 0).1 ≤ M1.1 := by have := hf _ _ (S2_adj_cs 1 0); rwa [hCf 0, hM1] at this
    have hP2M2 : (P 2).1 ≤ M2.1 := by have := hf _ _ (S2_adj_bs 2 0); rwa [hPf 2, hM2] at this
    have hC0M2 : (C 0).1 ≤ M2.1 := by have := hf _ _ (S2_adj_cs 2 0); rwa [hCf 0, hM2] at this
    have hP2C0 : P 2 ≠ C 0 := fun h => by
      have : bIdx 2 = cIdx 0 := f.injective (by rw [hPf 2, hCf 0, h]); simp [bIdx, cIdx] at this
    have hP1C0 : P 1 ≠ C 0 := fun h => by
      have : bIdx 1 = cIdx 0 := f.injective (by rw [hPf 1, hCf 0, h]); simp [bIdx, cIdx] at this
    have hMeq := three_pts_on_lines_eq (M₂ := M) hP1C0 hP2C0.symm hP1M1 hC0M1 hC0M2 hP2M2 le_sup_right le_sup_left
    have : sIdx 1 0 = sIdx 2 0 := f.injective (by rw [hM1, hM2, hMeq])
    simp [sIdx] at this
  exact ⟨P, C, hPf, hCf, hP12, hnrel12, hC01, horth⟩

/-- Dual helper: if `f : S2 → WGraph K` is injective and maps base `0` to `Sum.inr`,
then bases `0, 1, 2` and centers `3, 4` all lie in `Line K`, bases are pairwise disjoint,
and centers intersect all 3 bases nontrivially. -/
lemma S2_bases_centers_disjoint_line {f : Fin 11 ↪ Pt K ⊕ Line K}
    (hf : ∀ a b, S2.Adj a b → (WGraph K).Adj (f a) (f b))
    {M0 : Line K} (h0 : f 0 = Sum.inr M0) :
    ∃ (M : Fin 3 → Line K) (C : Fin 2 → Line K),
      (∀ i : Fin 3, f (bIdx i) = Sum.inr (M i)) ∧
      (∀ j : Fin 2, f (cIdx j) = Sum.inr (C j)) ∧
      (∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → (M i₁).1 ⊓ (M i₂).1 = ⊥) ∧
      C 0 ≠ C 1 ∧
      ∀ (i : Fin 3) (j : Fin 2), (C j).1 ⊓ (M i).1 ≠ ⊥ := by
  have hb0 : f (bIdx 0) = Sum.inr M0 := h0
  have hsub_inl : ∀ (i : Fin 3) (j : Fin 2), ∃ P : Pt K, f (sIdx i j) = Sum.inl P := by
    have h05 : (WGraph K).Adj (f (bIdx 0)) (f (sIdx 0 0)) := hf _ _ (S2_adj_bs 0 0)
    have h53 : (WGraph K).Adj (f (sIdx 0 0)) (f (cIdx 0)) := (WGraph K).symm.symm _ _ (hf _ _ (S2_adj_cs 0 0))
    have h08 : (WGraph K).Adj (f (bIdx 0)) (f (sIdx 0 1)) := hf _ _ (S2_adj_bs 0 1)
    have h84 : (WGraph K).Adj (f (sIdx 0 1)) (f (cIdx 1)) := (WGraph K).symm.symm _ _ (hf _ _ (S2_adj_cs 0 1))
    have h5_l : (f (sIdx 0 0)).isRight = false := by
      have := WGraph_color_proper _ _ h05; rw [hb0] at this; cases h : f (sIdx 0 0) <;> simp [h] at this ⊢
    have h3_r : (f (cIdx 0)).isRight = true := by
      have := WGraph_color_proper _ _ h53; rw [h5_l] at this; cases h : f (cIdx 0) <;> simp [h] at this ⊢
    have h8_l : (f (sIdx 0 1)).isRight = false := by
      have := WGraph_color_proper _ _ h08; rw [hb0] at this; cases h : f (sIdx 0 1) <;> simp [h] at this ⊢
    have h4_r : (f (cIdx 1)).isRight = true := by
      have := WGraph_color_proper _ _ h84; rw [h8_l] at this; cases h : f (cIdx 1) <;> simp [h] at this ⊢
    intro i j
    have hadj : (WGraph K).Adj (f (cIdx j)) (f (sIdx i j)) := hf _ _ (S2_adj_cs i j)
    have hc : (f (cIdx j)).isRight = true := by fin_cases j; exact h3_r; exact h4_r
    have hcol := WGraph_color_proper _ _ hadj
    rw [hc] at hcol
    cases h : f (sIdx i j) with
    | inl P => exact ⟨P, rfl⟩
    | inr _ => simp [h] at hcol
  have hbase_inr : ∀ i : Fin 3, ∃ M : Line K, f (bIdx i) = Sum.inr M := by
    intro i
    obtain ⟨P, hP⟩ := hsub_inl i 0
    have hadj : (WGraph K).Adj (f (bIdx i)) (f (sIdx i 0)) := hf _ _ (S2_adj_bs i 0)
    rw [hP] at hadj
    cases h : f (bIdx i) with
    | inr M => exact ⟨M, rfl⟩
    | inl _ => rw [h] at hadj; exact False.elim hadj
  have hctr_inr : ∀ j : Fin 2, ∃ C : Line K, f (cIdx j) = Sum.inr C := by
    intro j
    obtain ⟨P, hP⟩ := hsub_inl 0 j
    have hadj : (WGraph K).Adj (f (cIdx j)) (f (sIdx 0 j)) := hf _ _ (S2_adj_cs 0 j)
    rw [hP] at hadj
    cases h : f (cIdx j) with
    | inr C => exact ⟨C, rfl⟩
    | inl _ => rw [h] at hadj; exact False.elim hadj
  let M : Fin 3 → Line K := fun i => Classical.choose (hbase_inr i)
  let C : Fin 2 → Line K := fun j => Classical.choose (hctr_inr j)
  have hMf : ∀ i : Fin 3, f (bIdx i) = Sum.inr (M i) := fun i => Classical.choose_spec (hbase_inr i)
  have hCf : ∀ j : Fin 2, f (cIdx j) = Sum.inr (C j) := fun j => Classical.choose_spec (hctr_inr j)
  have hC01 : C 0 ≠ C 1 := fun h => by
    have : cIdx 0 = cIdx 1 := f.injective (by rw [hCf 0, hCf 1, h]); simp [cIdx] at this
  have hinter : ∀ (i : Fin 3) (j : Fin 2), (C j).1 ⊓ (M i).1 ≠ ⊥ := by
    intro i j
    obtain ⟨P, hP⟩ := hsub_inl i j
    have h1 : P.1 ≤ (M i).1 := by have := hf _ _ (S2_adj_bs i j); rwa [hMf i, hP] at this
    have h2 : P.1 ≤ (C j).1 := by have := hf _ _ (S2_adj_cs i j); rwa [hCf j, hP] at this
    intro hbot
    have hle : P.1 ≤ ⊥ := hbot ▸ le_inf h2 h1
    have h0 := Submodule.finrank_mono hle
    rw [P.2, finrank_bot] at h0; omega
  have hdisj : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → (M i₁).1 ⊓ (M i₂).1 = ⊥ := by
    intro i₁ i₂ hne
    by_contra hne_bot
    obtain ⟨v, ⟨hv1, hv2⟩, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let Q : Pt K := ⟨Submodule.span K {v}, finrank_span_singleton hv0⟩
    have hQM1 : Q.1 ≤ (M i₁).1 := span_le_of_mem hv1
    have hQM2 : Q.1 ≤ (M i₂).1 := span_le_of_mem hv2
    obtain ⟨P1, hP1⟩ := hsub_inl i₁ 0
    obtain ⟨P2, hP2⟩ := hsub_inl i₂ 0
    have hP1M1 : P1.1 ≤ (M i₁).1 := by have := hf _ _ (S2_adj_bs i₁ 0); rwa [hMf i₁, hP1] at this
    have hP1C0 : P1.1 ≤ (C 0).1 := by have := hf _ _ (S2_adj_cs i₁ 0); rwa [hCf 0, hP1] at this
    have hP2M2 : P2.1 ≤ (M i₂).1 := by have := hf _ _ (S2_adj_bs i₂ 0); rwa [hMf i₂, hP2] at this
    have hP2C0 : P2.1 ≤ (C 0).1 := by have := hf _ _ (S2_adj_cs i₂ 0); rwa [hCf 0, hP2] at this
    have hP12 : P1 ≠ P2 := fun h => by
      have heq : sIdx i₁ 0 = sIdx i₂ 0 := f.injective (by rw [hP1, hP2, h])
      have hv := congrArg Fin.val heq; simp only [sIdx] at hv
      exact hne (Fin.ext (by omega))
    have hM1C0 : M i₁ ≠ C 0 := fun h => by
      have heq : bIdx i₁ = cIdx 0 := f.injective (by rw [hMf i₁, hCf 0, h])
      have hv := congrArg Fin.val heq; simp only [bIdx, cIdx] at hv
      have := i₁.isLt; omega
    have hM2C0 : M i₂ ≠ C 0 := fun h => by
      have heq : bIdx i₂ = cIdx 0 := f.injective (by rw [hMf i₂, hCf 0, h])
      have hv := congrArg Fin.val heq; simp only [bIdx, cIdx] at hv
      have := i₂.isLt; omega
    by_cases hQP1 : Q = P1
    · rw [hQP1] at hQM2
      have hdim := finrank_sup_eq_two hP12
      have h1 : P1.1 ⊔ P2.1 = (M i₂).1 := Submodule.eq_of_le_of_finrank_eq (sup_le hQM2 hP2M2) (by rw [hdim, (M i₂).2.1])
      have h2 : P1.1 ⊔ P2.1 = (C 0).1 := Submodule.eq_of_le_of_finrank_eq (sup_le hP1C0 hP2C0) (by rw [hdim, (C 0).2.1])
      exact hM2C0 (Subtype.ext (h1.symm.trans h2))
    · by_cases hQP2 : Q = P2
      · rw [hQP2] at hQM1
        have hdim := finrank_sup_eq_two hP12
        have h1 : P1.1 ⊔ P2.1 = (M i₁).1 := Submodule.eq_of_le_of_finrank_eq (sup_le hP1M1 hQM1) (by rw [hdim, (M i₁).2.1])
        have h2 : P1.1 ⊔ P2.1 = (C 0).1 := Submodule.eq_of_le_of_finrank_eq (sup_le hP1C0 hP2C0) (by rw [hdim, (C 0).2.1])
        exact hM1C0 (Subtype.ext (h1.symm.trans h2))
      · exact hM1C0 (three_pts_on_lines_eq hQP1 hP12 hQM1 hP1M1 hP1C0 hP2C0 hP2M2 hQM2)
  exact ⟨M, C, hMf, hCf, hdisj, hC01, hinter⟩

/-- Characteristic `2`: `WGraph K` avoids every member of `J`! -/
lemma WGraph_J_free_char2 (h2 : (2 : K) = 0) (q : Fin 21 → Fin 21) (hq : AdmissibleJ q) :
    ¬ ContainsSubgraph (WGraph K) (quotGraph J0 colorJ0 J0_color_proper q hq.1) := by
  rintro ⟨g, hg⟩
  have h_core : ∀ (φ : Fin 21 → Pt K ⊕ Line K),
      (∀ u v, J0.Adj u v → (WGraph K).Adj (φ u) (φ v)) →
      Function.Injective (φ ∘ embJ1) →
      Function.Injective (φ ∘ embJ2) →
      φ 0 ≠ φ 11 → False := by
    intro φ hφ_adj hf1_inj hf2_inj h011_ne
    let f₁ : Fin 11 ↪ Pt K ⊕ Line K := ⟨φ ∘ embJ1, hf1_inj⟩
    let f₂ : Fin 11 ↪ Pt K ⊕ Line K := ⟨φ ∘ embJ2, hf2_inj⟩
    have hf1_adj : ∀ a b, S2.Adj a b → (WGraph K).Adj (f₁ a) (f₁ b) :=
      fun a b hab => hφ_adj _ _ (Or.inl ⟨a, b, hab, rfl, rfl⟩)
    have hf2_adj : ∀ a b, S2.Adj a b → (WGraph K).Adj (f₂ a) (f₂ b) :=
      fun a b hab => hφ_adj _ _ (Or.inr (Or.inl ⟨a, b, hab, rfl, rfl⟩))
    have h0_20 : (WGraph K).Adj (φ 0) (φ 20) := hφ_adj 0 20 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
    have h11_20 : (WGraph K).Adj (φ 11) (φ 20) := hφ_adj 11 20 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
    have hf1_0 : f₁ 0 = φ 0 := congrArg φ (by decide : embJ1 0 = 0)
    have hf2_0 : f₂ 0 = φ 11 := congrArg φ (by decide : embJ2 0 = 11)
    have hf12_1 : f₂ (bIdx 1) = f₁ (bIdx 1) := congrArg φ (by decide : embJ2 (bIdx 1) = embJ1 (bIdx 1))
    have hf12_2 : f₂ (bIdx 2) = f₁ (bIdx 2) := congrArg φ (by decide : embJ2 (bIdx 2) = embJ1 (bIdx 2))
    cases h0 : φ 0 with
    | inl P0 =>
      cases h20 : φ 20 with
      | inl _ => rw [h0, h20] at h0_20; exact h0_20
      | inr Mlam =>
        cases h11 : φ 11 with
        | inr _ => rw [h11, h20] at h11_20; exact h11_20
        | inl P11 =>
          rw [h0, h20] at h0_20; rw [h11, h20] at h11_20
          obtain ⟨P, C, hPf, _, hP12, hnrel12, hC01, hPorth⟩ :=
            S2_bases_centers_disjoint_pt hf1_adj (hf1_0.trans h0)
          obtain ⟨Q, D, hQf, _, _, _, hD01, hQorth⟩ :=
            S2_bases_centers_disjoint_pt hf2_adj (hf2_0.trans h11)
          have hP0eq : P 0 = P0 := Sum.inl.inj ((hPf 0).symm.trans (hf1_0.trans h0))
          have hQ0eq : Q 0 = P11 := Sum.inl.inj ((hQf 0).symm.trans (hf2_0.trans h11))
          have hQ1eq : Q 1 = P 1 := Sum.inl.inj ((hQf 1).symm.trans (hf12_1.trans (hPf 1)))
          have hQ2eq : Q 2 = P 2 := Sum.inl.inj ((hQf 2).symm.trans (hf12_2.trans (hPf 2)))
          have hx12 : P0 ≠ P11 := fun h => h011_ne (by rw [h0, h11, h])
          have horth_x : P0.1 ≤ perp P11.1 := h0_20.trans (Mlam.2.2.trans (perp_antitone h11_20))
          exact no_J_on_points hP12 hnrel12 hx12 horth_x hC01 hD01
            (hPorth 1 0).1 (hPorth 2 0).1 (hP0eq ▸ (hPorth 0 0).2)
            (hPorth 1 1).1 (hPorth 2 1).1 (hP0eq ▸ (hPorth 0 1).2)
            (hQ1eq ▸ (hQorth 1 0).1) (hQ2eq ▸ (hQorth 2 0).1) (hQ0eq ▸ (hQorth 0 0).2)
            (hQ1eq ▸ (hQorth 1 1).1) (hQ2eq ▸ (hQorth 2 1).1) (hQ0eq ▸ (hQorth 0 1).2)
    | inr M0 =>
      cases h20 : φ 20 with
      | inr _ => rw [h0, h20] at h0_20; exact h0_20
      | inl Plam =>
        cases h11 : φ 11 with
        | inl _ => rw [h11, h20] at h11_20; exact h11_20
        | inr M11 =>
          rw [h0, h20] at h0_20; rw [h11, h20] at h11_20
          obtain ⟨M, C, hMf, _, hMdisj, hC01, hMinter⟩ :=
            S2_bases_centers_disjoint_line hf1_adj (hf1_0.trans h0)
          obtain ⟨N, D, hNf, _, hNdisj, hD01, hNinter⟩ :=
            S2_bases_centers_disjoint_line hf2_adj (hf2_0.trans h11)
          have hM0eq : M 0 = M0 := Sum.inr.inj ((hMf 0).symm.trans (hf1_0.trans h0))
          have hN0eq : N 0 = M11 := Sum.inr.inj ((hNf 0).symm.trans (hf2_0.trans h11))
          have hN1eq : N 1 = M 1 := Sum.inr.inj ((hNf 1).symm.trans (hf12_1.trans (hMf 1)))
          have hN2eq : N 2 = M 2 := Sum.inr.inj ((hNf 2).symm.trans (hf12_2.trans (hMf 2)))
          have h33' : M0 ≠ M11 := fun h => h011_ne (by rw [h0, h11, h])
          have hinter33' : M0.1 ⊓ M11.1 ≠ ⊥ := by
            intro hbot
            have hle : Plam.1 ≤ ⊥ := hbot ▸ le_inf h0_20 h11_20
            have hdim := Submodule.finrank_mono hle
            rw [Plam.2, finrank_bot] at hdim; omega
          exact no_J_on_lines_char2 h2
            (hMdisj 1 2 (by decide))
            (hM0eq ▸ hMdisj 1 0 (by decide)) (hM0eq ▸ hMdisj 2 0 (by decide))
            (hN1eq ▸ hN0eq ▸ hNdisj 1 0 (by decide)) (hN2eq ▸ hN0eq ▸ hNdisj 2 0 (by decide))
            h33' hinter33' hC01 hD01
            (hMinter 1 0) (hMinter 2 0) (hM0eq ▸ hMinter 0 0)
            (hMinter 1 1) (hMinter 2 1) (hM0eq ▸ hMinter 0 1)
            (hN1eq ▸ hNinter 1 0) (hN2eq ▸ hNinter 2 0) (hN0eq ▸ hNinter 0 0)
            (hN1eq ▸ hNinter 1 1) (hN2eq ▸ hNinter 2 1) (hN0eq ▸ hNinter 0 1)
  exact h_core (fun u => g (projMap q u))
    (fun u v huv => hg _ _ ⟨u, v, huv, rfl, rfl⟩)
    (fun a b hab => hq.2.1 ((projMap_eq_iff q _ _).mp (g.injective hab)))
    (fun a b hab => hq.2.2.1 ((projMap_eq_iff q _ _).mp (g.injective hab)))
    (fun h => hq.2.2.2 ((projMap_eq_iff q 0 11).mp (g.injective h)))

/-- Characteristic `≠ 2`: `WGraph K` avoids every member of `K`! -/
lemma WGraph_K_free_odd (h2 : (2 : K) ≠ 0) (q : Fin 30 → Fin 30) (hq : AdmissibleK q) :
    ¬ ContainsSubgraph (WGraph K) (quotGraph K0 colorK0 K0_color_proper q hq.1) := by
  rintro ⟨g, hg⟩
  have h_core : ∀ (φ : Fin 30 → Pt K ⊕ Line K),
      (∀ u v, K0.Adj u v → (WGraph K).Adj (φ u) (φ v)) →
      Function.Injective (φ ∘ embK1) →
      Function.Injective (φ ∘ embK2) → False := by
    intro φ hφ_adj hf1_inj hf2_inj
    have hbridge : (WGraph K).Adj (φ 3) (φ 18) := hφ_adj 3 18 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hex_S3 : ∃ (f : Fin 15 ↪ Pt K ⊕ Line K),
        (∀ a b, S3.Adj a b → (WGraph K).Adj (f a) (f b)) ∧ (f 3).isRight = true := by
      cases h3 : φ 3 with
      | inr M =>
        refine ⟨⟨φ ∘ embK1, hf1_inj⟩, fun a b hab => hφ_adj _ _ (Or.inl ⟨a, b, hab, rfl, rfl⟩), ?_⟩
        change (φ (embK1 3)).isRight = true
        have : embK1 3 = (3 : Fin 30) := by decide
        rw [this, h3]; rfl
      | inl P =>
        cases h18 : φ 18 with
        | inl _ => rw [h3, h18] at hbridge; exact False.elim hbridge
        | inr M =>
          refine ⟨⟨φ ∘ embK2, hf2_inj⟩, fun a b hab => hφ_adj _ _ (Or.inr (Or.inl ⟨a, b, hab, rfl, rfl⟩)), ?_⟩
          change (φ (embK2 3)).isRight = true
          have : embK2 3 = (18 : Fin 30) := by decide
          rw [this, h18]; rfl
    obtain ⟨f, hf, hf3r⟩ := hex_S3
    let emb23 : Fin 11 ↪ Fin 15 :=
      ⟨fun a => if a.val < 5 then ⟨a.val, by omega⟩ else ⟨a.val + 1, by omega⟩,
       fun a b h => by
         by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5 <;>
           simp [ha, hb] at h <;> ext <;> omega⟩
    have hemb23_adj : ∀ a b, S2.Adj a b → S3.Adj (emb23 a) (emb23 b) := by
      intro a b hab
      rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨i, ⟨j.val, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
        · have ha5 : a.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_pos ha5]; exact h1
        · have hb5 : ¬ b.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_neg hb5]; dsimp; omega
      · refine ⟨i, ⟨j.val, by omega⟩, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
        · have ha5 : a.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_pos ha5]; exact h1
        · have hb5 : ¬ b.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_neg hb5]; dsimp; omega
      · refine ⟨i, ⟨j.val, by omega⟩, Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
        · have hb5 : b.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_pos hb5]; exact h1
        · have ha5 : ¬ a.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_neg ha5]; dsimp; omega
      · refine ⟨i, ⟨j.val, by omega⟩, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
        · have hb5 : b.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_pos hb5]; exact h1
        · have ha5 : ¬ a.val < 5 := by omega
          dsimp only [emb23, Function.Embedding.coeFn_mk]
          rw [if_neg ha5]; dsimp; omega
    have hf0r : ∃ M0 : Line K, f 0 = Sum.inr M0 := by
      have e36 : (WGraph K).Adj (f 3) (f 6) := hf 3 6 ⟨0, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      have e60 : (WGraph K).Adj (f 6) (f 0) := hf 6 0 ⟨0, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      have h6l : (f 6).isRight = false := by
        have := WGraph_color_proper _ _ e36; rw [hf3r] at this; cases h : f 6 <;> simp [h] at this ⊢
      have h0r : (f 0).isRight = true := by
        have := WGraph_color_proper _ _ e60; rw [h6l] at this; cases h : f 0 <;> simp [h] at this ⊢
      cases h : f 0 with
      | inl _ => simp [h] at h0r
      | inr M0 => exact ⟨M0, rfl⟩
    obtain ⟨M0, hM0⟩ := hf0r
    let f2 : Fin 11 ↪ Pt K ⊕ Line K := emb23.trans f
    have hf2_adj : ∀ a b, S2.Adj a b → (WGraph K).Adj (f2 a) (f2 b) :=
      fun a b hab => hf _ _ (hemb23_adj a b hab)
    have hf2_0 : f2 0 = Sum.inr M0 := (congrArg f (by decide : emb23 0 = 0)).trans hM0
    obtain ⟨M, C, hMf, hCf, hMdisj, hC01, hMinter⟩ :=
      S2_bases_centers_disjoint_line hf2_adj hf2_0
    have hfi_eq : ∀ i : Fin 3, f ⟨i.val, by omega⟩ = Sum.inr (M i) := by
      intro i
      have h1 := hMf i
      have h2 : f2 (bIdx i) = f ⟨i.val, by omega⟩ := by
        simp only [f2, Function.Embedding.trans_apply, emb23, bIdx, Function.Embedding.coeFn_mk]
        have hlt : i.val < 5 := by omega
        simp [hlt]
      exact h2.symm.trans h1
    have h12_inl : ∀ i : Fin 3, ∃ P : Pt K, f ⟨12 + i.val, by omega⟩ = Sum.inl P := by
      intro i
      have hadj : (WGraph K).Adj (f ⟨i.val, by omega⟩) (f ⟨12 + i.val, by omega⟩) :=
        hf ⟨i.val, by omega⟩ ⟨12 + i.val, by omega⟩ ⟨i, 2, Or.inl ⟨rfl, rfl⟩⟩
      rw [hfi_eq i] at hadj
      cases h : f ⟨12 + i.val, by omega⟩ with
      | inl P => exact ⟨P, h⟩
      | inr _ => rw [h] at hadj; exact False.elim hadj
    have hN3_inr : ∃ N₃ : Line K, f 5 = Sum.inr N₃ := by
      obtain ⟨P, hP⟩ := h12_inl 0
      have hadj : (WGraph K).Adj (f 5) (f ⟨12 + (0 : Fin 3).val, by omega⟩) :=
        hf 5 ⟨12 + (0 : Fin 3).val, by omega⟩ ⟨0, 2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [hP] at hadj
      cases h : f 5 with
      | inr N₃ => exact ⟨N₃, rfl⟩
      | inl _ => rw [h] at hadj; exact False.elim hadj
    obtain ⟨N₃, hN3⟩ := hN3_inr
    have hN3_inter : ∀ i : Fin 3, N₃.1 ⊓ (M i).1 ≠ ⊥ := by
      intro i
      obtain ⟨P, hP⟩ := h12_inl i
      have h1 : P.1 ≤ (M i).1 := by
        have := hf ⟨i.val, by omega⟩ ⟨12 + i.val, by omega⟩ ⟨i, 2, Or.inl ⟨rfl, rfl⟩⟩
        rwa [hfi_eq i, hP] at this
      have h2 : P.1 ≤ N₃.1 := by
        have := hf 5 ⟨12 + i.val, by omega⟩ ⟨i, 2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rwa [hN3, hP] at this
      intro hbot
      have hle : P.1 ≤ ⊥ := hbot ▸ le_inf h2 h1
      have hdim := Submodule.finrank_mono hle
      rw [P.2, finrank_bot] at hdim; omega
    have hC0N3 : C 0 ≠ N₃ := fun h => by
      have h3 : f 3 = Sum.inr (C 0) := (congrArg f (by decide : emb23 (cIdx 0) = 3)).symm.trans (hCf 0)
      have : (3 : Fin 15) = 5 := f.injective (by rw [h3, hN3, h])
      omega
    have hC1N3 : C 1 ≠ N₃ := fun h => by
      have h4 : f 4 = Sum.inr (C 1) := (congrArg f (by decide : emb23 (cIdx 1) = 4)).symm.trans (hCf 1)
      have : (4 : Fin 15) = 5 := f.injective (by rw [h4, hN3, h])
      omega
    exact no_S3_on_lines_odd h2
      (hMdisj 0 1 (by decide)) (hMdisj 0 2 (by decide)) (hMdisj 1 2 (by decide))
      hC01 hC0N3 hC1N3
      (hMinter 0 0) (hMinter 1 0) (hMinter 2 0)
      (hMinter 0 1) (hMinter 1 1) (hMinter 2 1)
      (hN3_inter 0) (hN3_inter 1) (hN3_inter 2)
  exact h_core (fun u => g (projMap q u))
    (fun u v huv => hg _ _ ⟨u, v, huv, rfl, rfl⟩)
    (fun a b hab => hq.2.1 ((projMap_eq_iff q _ _).mp (g.injective hab)))
    (fun a b hab => hq.2.2 ((projMap_eq_iff q _ _).mp (g.injective hab)))

end SymplecticSpace

section FiniteCounting

open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

noncomputable instance : Fintype (Pt K) := Fintype.ofFinite _
noncomputable instance : Fintype (Line K) := Fintype.ofFinite _

/-- Number of nonzero vectors in a `d`-dimensional subspace `U ≤ (Fin 4 → K)` is `q^d - 1`. -/
lemma card_subspace_nonzero (U : Submodule K (Fin 4 → K)) :
    ((Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ U ∧ v ≠ 0)).card =
      (Fintype.card K) ^ (Module.finrank K U) - 1 := by
  classical
  have hcardU : Fintype.card U = (Fintype.card K) ^ (Module.finrank K U) :=
    Module.card_eq_pow_finrank (K := K) (V := U)
  have hbij : ((Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ U ∧ v ≠ 0)).card =
      ((Finset.univ : Finset U).erase 0).card := by
    refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      exact (Finset.mem_filter.mp hv).2.2 (congrArg Subtype.val h0)
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · intro u hu
      refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, fun h =>
        (Finset.mem_erase.mp hu).1 (Subtype.ext h)⟩, rfl⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardU]

/-- Exact point count: `|Pt K| = (q + 1) * (q^2 + 1)`. -/
lemma card_Pt :
    Fintype.card (Pt K) = (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1) := by
  classical
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let NZ := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ≠ 0)
  have hNZ : NZ.card = q ^ 4 - 1 := by
    have h := card_subspace_nonzero (K := K) ⊤
    simp only [Submodule.mem_top, true_and, finrank_top, Module.finrank_fin_fun] at h
    exact h
  -- Partition `NZ` by the 1-D subspace `P = K ∙ v ∈ Pt K`.
  have hpart : NZ.card = ∑ P : Pt K, (NZ.filter (fun v => v ∈ P.1)).card := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Pt K)) : Set (Pt K)) (fun P => NZ.filter (fun v => v ∈ P.1)) := by
      intro P₁ _ P₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2
      have h1 := eq_span_of_mem_finrank_one P₁.2 (Finset.mem_filter.mp hv1).2 hv0
      have h2 := eq_span_of_mem_finrank_one P₂.2 (Finset.mem_filter.mp hv2).2 hv0
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hunion : (Finset.univ : Finset (Pt K)).biUnion (fun P => NZ.filter (fun v => v ∈ P.1)) = NZ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, hv, _⟩; exact hv
      · intro hv
        have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
        exact ⟨⟨Submodule.span K {v}, finrank_span_singleton hv0⟩, hv, Submodule.mem_span_singleton_self v⟩
    conv_lhs => rw [← hunion]
    rw [Finset.card_biUnion hdisj]
  have hfiber : ∀ P : Pt K, (NZ.filter (fun v => v ∈ P.1)).card = q - 1 := by
    intro P
    have heq : NZ.filter (fun v => v ∈ P.1) =
        (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ P.1 ∧ v ≠ 0) := by
      ext v; simp [NZ]; tauto
    rw [heq, card_subspace_nonzero P.1, P.2, pow_one]
  rw [Finset.sum_congr rfl (fun P _ => hfiber P), Finset.sum_const, Finset.card_univ, smul_eq_mul] at hpart
  have hmul : (q - 1) * Fintype.card (Pt K) = (q - 1) * ((q + 1) * (q ^ 2 + 1)) := by
    have hq4 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q (by omega)
    have hfact : q ^ 4 - 1 = (q - 1) * ((q + 1) * (q ^ 2 + 1)) := by
      zify [show 1 ≤ q by omega, hq4]
      ring
    linarith [hNZ, hpart]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul

/-- Every point `P ∈ Pt K` lies on exactly `q + 1` lines. -/
lemma degree_Pt (P : Pt K) :
    ((Finset.univ : Finset (Line K)).filter (fun M => P.1 ≤ M.1)).card = Fintype.card K + 1 := by
  classical
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let W := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ perp P.1 ∧ v ∉ P.1)
  have hP_iso : P.1 ≤ perp P.1 := by
    obtain ⟨u, hu, hu0⟩ := exists_nonzero_of_finrank_pos (by omega : 0 < Module.finrank K P.1)
    have hsp := eq_span_of_mem_finrank_one P.2 hu hu0
    rw [← hsp]
    intro a ha b hb
    rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨β, rfl⟩
    rw [ω_smul_left, ω_smul_right, ω_self, mul_zero, mul_zero]
  have hW_card : W.card = q ^ 3 - q := by
    have h1 := card_subspace_nonzero (perp P.1)
    have h2 := card_subspace_nonzero P.1
    have hdimp : Module.finrank K (perp P.1) = 3 := by have := finrank_perp_add P.1; rw [P.2] at this; omega
    rw [hdimp] at h1; rw [P.2, pow_one] at h2
    let A := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ perp P.1 ∧ v ≠ 0)
    let B := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ P.1 ∧ v ≠ 0)
    have hsub : B ⊆ A := fun v hv => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hP_iso hv.1, hv.2⟩
    have hsdiff : A \ B = W := by
      ext v
      simp only [A, B, W, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hp, hv0⟩, hnot⟩
        exact ⟨hp, fun hP => hnot ⟨hP, hv0⟩⟩
      · rintro ⟨hp, hnotP⟩
        exact ⟨⟨hp, fun h0 => hnotP (h0 ▸ P.1.zero_mem)⟩, fun ⟨hP, _⟩ => hnotP hP⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub, h1, h2]
    have hq3 : q ≤ q ^ 3 := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    change q ^ 3 - 1 - (q - 1) = q ^ 3 - q
    omega
  -- Partition `W` by the unique line `M = P ⊔ K ∙ v` containing `P` and `v`.
  let LinesP := (Finset.univ : Finset (Line K)).filter (fun M => P.1 ≤ M.1)
  have hpart : W.card = ∑ M ∈ LinesP, (W.filter (fun v => v ∈ M.1)).card := by
    have hdisj : Set.PairwiseDisjoint (LinesP : Set (Line K)) (fun M => W.filter (fun v => v ∈ M.1)) := by
      intro M₁ hM1 M₂ hM2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvW := (Finset.mem_filter.mp hv1).1
      have hvnP : v ∉ P.1 := (Finset.mem_filter.mp hvW).2.2
      have hv0 : v ≠ 0 := fun h0 => hvnP (h0 ▸ P.1.zero_mem)
      let Q : Pt K := ⟨Submodule.span K {v}, finrank_span_singleton hv0⟩
      have hPQ : P ≠ Q := fun h => hvnP (by rw [h]; exact Submodule.mem_span_singleton_self v)
      have h1 : P.1 ⊔ Q.1 = M₁.1 := Submodule.eq_of_le_of_finrank_eq
        (sup_le (Finset.mem_filter.mp hM1).2 (span_le_of_mem (Finset.mem_filter.mp hv1).2))
        (by rw [finrank_sup_eq_two hPQ, M₁.2.1])
      have h2 : P.1 ⊔ Q.1 = M₂.1 := Submodule.eq_of_le_of_finrank_eq
        (sup_le (Finset.mem_filter.mp hM2).2 (span_le_of_mem (Finset.mem_filter.mp hv2).2))
        (by rw [finrank_sup_eq_two hPQ, M₂.2.1])
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hunion : LinesP.biUnion (fun M => W.filter (fun v => v ∈ M.1)) = W := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hvW, _⟩; exact hvW
      · intro hvW
        have hvp : v ∈ perp P.1 := (Finset.mem_filter.mp hvW).2.1
        have hvnP : v ∉ P.1 := (Finset.mem_filter.mp hvW).2.2
        have hv0 : v ≠ 0 := fun h0 => hvnP (h0 ▸ P.1.zero_mem)
        let Q : Pt K := ⟨Submodule.span K {v}, finrank_span_singleton hv0⟩
        have hPQ : P ≠ Q := fun h => hvnP (by rw [h]; exact Submodule.mem_span_singleton_self v)
        have hQ_pP : Q.1 ≤ perp P.1 := span_le_of_mem hvp
        have hP_pQ : P.1 ≤ perp Q.1 := (le_perp_perp P.1).trans (perp_antitone hQ_pP)
        have hQ_pQ : Q.1 ≤ perp Q.1 := by
          intro a ha b hb
          rcases Submodule.mem_span_singleton.mp ha with ⟨α, rfl⟩
          rcases Submodule.mem_span_singleton.mp hb with ⟨β, rfl⟩
          rw [ω_smul_left, ω_smul_right, ω_self, mul_zero, mul_zero]
        let M : Line K := ⟨P.1 ⊔ Q.1, finrank_sup_eq_two hPQ,
          by rw [perp_sup]; exact sup_le (le_inf hP_iso hP_pQ) (le_inf hQ_pP hQ_pQ)⟩
        exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, le_sup_left⟩, hvW,
          Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)⟩
    conv_lhs => rw [← hunion]
    rw [Finset.card_biUnion hdisj]
  have hfiber : ∀ M ∈ LinesP, (W.filter (fun v => v ∈ M.1)).card = q ^ 2 - q := by
    intro M hM
    have hPM : P.1 ≤ M.1 := (Finset.mem_filter.mp hM).2
    have hMpP : M.1 ≤ perp P.1 := M.2.2.trans (perp_antitone hPM)
    let A := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ M.1 ∧ v ≠ 0)
    let B := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ P.1 ∧ v ≠ 0)
    have hsub : B ⊆ A := fun v hv => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hPM hv.1, hv.2⟩
    have hsdiff : A \ B = W.filter (fun v => v ∈ M.1) := by
      ext v
      simp only [A, B, W, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hvM, hv0⟩, hnot⟩
        exact ⟨⟨hMpP hvM, fun hvP => hnot ⟨hvP, hv0⟩⟩, hvM⟩
      · rintro ⟨⟨_, hvnP⟩, hvM⟩
        exact ⟨⟨hvM, fun h0 => hvnP (h0 ▸ P.1.zero_mem)⟩, fun ⟨hvP, _⟩ => hvnP hvP⟩
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub, card_subspace_nonzero M.1, card_subspace_nonzero P.1,
        M.2.1, P.2, pow_one]
    have hq_sq : q ≤ q ^ 2 := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    change q ^ 2 - 1 - (q - 1) = q ^ 2 - q
    omega
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hpart
  have hq_sq : q ≤ q ^ 2 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq_cube : q ≤ q ^ 3 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : (q ^ 2 - q) * LinesP.card = (q ^ 2 - q) * (q + 1) := by
    have hfact : q ^ 3 - q = (q ^ 2 - q) * (q + 1) := by
      zify [hq_cube, hq_sq]
      ring
    linarith [hW_card, hpart]
  have hpos : 0 < q ^ 2 - q := by
    have : q < q ^ 2 := by
      calc q = q * 1 := (mul_one q).symm
        _ < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = q ^ 2 := (sq q).symm
    omega
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

/-- Every line `M ∈ Line K` contains exactly `q + 1` points. -/
lemma degree_Line (M : Line K) :
    ((Finset.univ : Finset (Pt K)).filter (fun P => P.1 ≤ M.1)).card = Fintype.card K + 1 := by
  classical
  let q := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let NZM := (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ M.1 ∧ v ≠ 0)
  have hNZM : NZM.card = q ^ 2 - 1 := by
    rw [card_subspace_nonzero M.1, M.2.1]
  let PtsM := (Finset.univ : Finset (Pt K)).filter (fun P => P.1 ≤ M.1)
  have hpart : NZM.card = ∑ P ∈ PtsM, (NZM.filter (fun v => v ∈ P.1)).card := by
    have hdisj : Set.PairwiseDisjoint (PtsM : Set (Pt K)) (fun P => NZM.filter (fun v => v ∈ P.1)) := by
      intro P₁ _ P₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv1).1).2.2
      have h1 := eq_span_of_mem_finrank_one P₁.2 (Finset.mem_filter.mp hv1).2 hv0
      have h2 := eq_span_of_mem_finrank_one P₂.2 (Finset.mem_filter.mp hv2).2 hv0
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hunion : PtsM.biUnion (fun P => NZM.filter (fun v => v ∈ P.1)) = NZM := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hv, _⟩; exact hv
      · intro hv
        have hvM := (Finset.mem_filter.mp hv).2.1
        have hv0 := (Finset.mem_filter.mp hv).2.2
        let P : Pt K := ⟨Submodule.span K {v}, finrank_span_singleton hv0⟩
        exact ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, span_le_of_mem hvM⟩,
          hv, Submodule.mem_span_singleton_self v⟩
    conv_lhs => rw [← hunion]
    rw [Finset.card_biUnion hdisj]
  have hfiber : ∀ P ∈ PtsM, (NZM.filter (fun v => v ∈ P.1)).card = q - 1 := by
    intro P hP
    have hPM : P.1 ≤ M.1 := (Finset.mem_filter.mp hP).2
    have heq : NZM.filter (fun v => v ∈ P.1) =
        (Finset.univ : Finset (Fin 4 → K)).filter (fun v => v ∈ P.1 ∧ v ≠ 0) := by
      ext v; simp only [NZM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨_, h0⟩, hP⟩ => ⟨hP, h0⟩, fun ⟨hP, h0⟩ => ⟨⟨hPM hP, h0⟩, hP⟩⟩
    rw [heq, card_subspace_nonzero P.1, P.2, pow_one]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hpart
  have hmul : (q - 1) * PtsM.card = (q - 1) * (q + 1) := by
    have hq2' : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
    have hfact : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, hq2']; ring
    linarith [hNZM, hpart]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul

/-- Exact vertex and edge counts of `WGraph K`. -/
lemma WGraph_counts :
    Fintype.card (Pt K ⊕ Line K) = 2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1) ∧
    (WGraph K).edgeSet.ncard = (Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1) := by
  classical
  let q := Fintype.card K
  let Inc := ((Finset.univ : Finset (Pt K)) ×ˢ (Finset.univ : Finset (Line K))).filter
    (fun pm => pm.1.1 ≤ pm.2.1)
  have hInc_P : Inc.card = Fintype.card (Pt K) * (q + 1) := by
    have h1 : Inc.card = ∑ P : Pt K, ((Finset.univ : Finset (Line K)).filter (fun M => P.1 ≤ M.1)).card := by
      simp_rw [Inc, Finset.card_filter]
      rw [Finset.sum_product]
    rw [h1, Finset.sum_congr rfl (fun P _ => degree_Pt P), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hInc_L : Inc.card = Fintype.card (Line K) * (q + 1) := by
    have h1 : Inc.card = ∑ M : Line K, ((Finset.univ : Finset (Pt K)).filter (fun P => P.1 ≤ M.1)).card := by
      simp_rw [Inc, Finset.card_filter]
      rw [Finset.sum_product_right]
    rw [h1, Finset.sum_congr rfl (fun M _ => degree_Line M), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcardL : Fintype.card (Line K) = (q + 1) * (q ^ 2 + 1) := by
    have h := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) (hInc_L.symm.trans hInc_P)
    rw [h, card_Pt]
  have hV : Fintype.card (Pt K ⊕ Line K) = 2 * (q + 1) * (q ^ 2 + 1) := by
    rw [Fintype.card_sum, card_Pt, hcardL]; ring
  have hE : (WGraph K).edgeFinset.card = Inc.card := by
    symm
    refine Finset.card_bij (fun pm _ => s(Sum.inl pm.1, Sum.inr pm.2)) ?_ ?_ ?_
    · intro pm hpm
      simp only [mem_edgeFinset, mem_edgeSet, WGraph]
      exact (Finset.mem_filter.mp hpm).2
    · intro pm₁ _ pm₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact False.elim (Sum.inl_ne_inr h1)
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, WGraph] at he
        cases u with
        | inl P =>
          cases v with
          | inl _ => exact False.elim he
          | inr M =>
            exact ⟨(P, M), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, he⟩, rfl⟩
        | inr M =>
          cases v with
          | inr _ => exact False.elim he
          | inl P =>
            exact ⟨(P, M), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, he⟩, Sym2.eq_swap⟩
  refine ⟨hV, ?_⟩
  rw [← coe_edgeFinset (WGraph K), Set.ncard_coe_finset, hE, hInc_P, card_Pt]
  ring

end FiniteCounting

section LowerBounds

/-- Transport a graph `WGraph K` onto `Fin n_q` preserving `H`-freeness and edge count. -/
lemma WGraph_on_Fin {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {k : ℕ} {H : SimpleGraph (Fin k)} (hfree : ¬ ContainsSubgraph (WGraph K) H) :
    ∃ G : SimpleGraph (Fin (2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1))),
      ¬ ContainsSubgraph G H ∧
      G.edgeSet.ncard = (Fintype.card K + 1) ^ 2 * (Fintype.card K ^ 2 + 1) := by
  classical
  have ⟨hV, hE⟩ := WGraph_counts (K := K)
  let e : Pt K ⊕ Line K ≃ Fin (2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1)) :=
    (Fintype.equivFin (Pt K ⊕ Line K)).trans (Fin.castOrderIso hV).toEquiv
  let G : SimpleGraph (Fin (2 * (Fintype.card K + 1) * (Fintype.card K ^ 2 + 1))) :=
    { Adj := fun a b => (WGraph K).Adj (e.symm a) (e.symm b)
      symm := ⟨fun _ _ h => (WGraph K).symm.symm _ _ h⟩
      loopless := ⟨fun a h => (WGraph K).loopless.irrefl (e.symm a) h⟩ }
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact hfree ⟨f.trans e.symm.toEmbedding, fun u v huv => hf u v huv⟩
  · have himg : G.edgeFinset = (WGraph K).edgeFinset.image (Sym2.map e) := by
      ext ed
      induction ed using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
        constructor
        · intro hab
          refine ⟨s(e.symm a, e.symm b), hab, ?_⟩
          simp [Sym2.map_mk]
        · rintro ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with
          | _ x y =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [G] using he₀
            · simpa [G] using (WGraph K).symm.symm _ _ he₀
    rw [← coe_edgeFinset G, Set.ncard_coe_finset, himg,
        Finset.card_image_of_injective _ (Sym2.map.injective e.injective),
        ← Set.ncard_coe_finset (WGraph K).edgeFinset, coe_edgeFinset, hE]

/-- Existence of a power of 2 `q = 2^j` (`j ≥ 1`) with `2(q+1)(q^2+1) ≤ n ≤ 30 q^3` for `n ≥ 2000`. -/
lemma exists_pow2_quadrangle_order {n : ℕ} (hn : 2000 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧
      2 * (2 ^ j + 1) * ((2 ^ j) ^ 2 + 1) ≤ n ∧
      n ≤ 30 * (2 ^ j) ^ 3 := by
  let S := (Finset.range (n + 1)).filter (fun j => 1 ≤ j ∧ 2 * (2 ^ j + 1) * ((2 ^ j) ^ 2 + 1) ≤ n)
  have h1S : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    omega
  let j := S.max' ⟨1, h1S⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  have hj1 : 1 ≤ j := (Finset.mem_filter.mp hjS).2.1
  have hjle : 2 * (2 ^ j + 1) * ((2 ^ j) ^ 2 + 1) ≤ n := (Finset.mem_filter.mp hjS).2.2
  have hq2 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
  have hj_lt_n : j + 1 < n + 1 := by
    have hpow : j < 2 ^ j := Nat.lt_two_pow_self
    have hbig : 2 ^ j < n := by nlinarith
    omega
  have hj1_not : j + 1 ∉ S := fun h => by
    have := Finset.le_max' S (j + 1) h
    omega
  have hn_lt : n < 2 * (2 ^ (j + 1) + 1) * ((2 ^ (j + 1)) ^ 2 + 1) := by
    by_contra h
    push Not at h
    exact hj1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt_n, by omega, h⟩)
  refine ⟨j, hj1, hjle, ?_⟩
  have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  rw [h2j1] at hn_lt
  nlinarith

/-- Existence of an odd prime `p` with `2(p+1)(p^2+1) ≤ n ≤ 80 p^3` for `n ≥ 2000`. -/
lemma exists_odd_prime_quadrangle_order {n : ℕ} (hn : 2000 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧
      2 * (p + 1) * (p ^ 2 + 1) ≤ n ∧
      n ≤ 80 * p ^ 3 := by
  let S := (Finset.range (n + 1)).filter (fun m => 2 ≤ m ∧ 2 * (2 * m + 1) * ((2 * m) ^ 2 + 1) ≤ n)
  have h2S : 2 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    omega
  let m := S.max' ⟨2, h2S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨2, h2S⟩
  have hm2 : 2 ≤ m := (Finset.mem_filter.mp hmS).2.1
  have hmle : 2 * (2 * m + 1) * ((2 * m) ^ 2 + 1) ≤ n := (Finset.mem_filter.mp hmS).2.2
  have hm_lt_n : m + 1 < n + 1 := by nlinarith
  have hm1_not : m + 1 ∉ S := fun h => by
    have := Finset.le_max' S (m + 1) h
    omega
  have hn_lt : n < 2 * (2 * (m + 1) + 1) * ((2 * (m + 1)) ^ 2 + 1) := by
    by_contra h
    push Not at h
    exact hm1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt_n, by omega, h⟩)
  obtain ⟨p, hp_prime, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨p, hp_prime, by omega, ?_, ?_⟩
  · have hp2 : p ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hp2m 2
    calc 2 * (p + 1) * (p ^ 2 + 1)
        ≤ 2 * (2 * m + 1) * ((2 * m) ^ 2 + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ n := hmle
  · have h1 : 2 * (m + 1) + 1 ≤ 4 * m := by omega
    have h2 : (2 * (m + 1)) ^ 2 + 1 ≤ 10 * m ^ 2 := by nlinarith
    have h3 : n ≤ 80 * m ^ 3 := by nlinarith
    have h4 : m ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    nlinarith

/-- Helper: every member of `familyGraph` has at least one edge (since it has a cycle). -/
lemma familyGraph_hasEdge (i : FamilyIdx) :
    ∃ u v, (familyGraph i).Adj u v := by
  obtain ⟨_, _, v, p, hp⟩ := familyGraph_props i
  cases p with
  | nil => exact False.elim (hp.ne_nil rfl)
  | @cons _ b _ hab _ => exact ⟨v, b, hab⟩

/-- Helper for Proposition 4.3 (char 2 branch): if `H` is connected with an edge and avoided by
`WGraph (GaloisField 2 j)` for all `j ≥ 1`, then `n^4 ≤ 400^3 * (exGraph n H)^3` for `n ≥ 2000`. -/
lemma exGraph_lower_pow3_of_char2 {k : ℕ} (H : SimpleGraph (Fin k))
    (hconn : H.Connected) (hedge : ∃ u v, H.Adj u v)
    (hfree : ∀ (j : ℕ), 1 ≤ j →
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      ¬ ContainsSubgraph (WGraph (GaloisField 2 j)) H)
    {n : ℕ} (hn : 2000 ≤ n) :
    n ^ 4 ≤ 400 ^ 3 * (exGraph n H) ^ 3 := by
  classical
  obtain ⟨j, hj1, hnq, hn30⟩ := exists_pow2_quadrangle_order hn
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fintype (GaloisField 2 j) := Fintype.ofFinite (GaloisField 2 j)
  have hcardK : Fintype.card (GaloisField 2 j) = 2 ^ j := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 j (by omega)
  obtain ⟨G, hGfree, hGcard⟩ := WGraph_on_Fin (K := GaloisField 2 j) (hfree j hj1)
  have hnq' : 2 * (Fintype.card (GaloisField 2 j) + 1) * (Fintype.card (GaloisField 2 j) ^ 2 + 1) ≤ n := by
    rw [hcardK]; exact hnq
  have hGcard' : G.edgeSet.ncard = (2 ^ j + 1) ^ 2 * ((2 ^ j) ^ 2 + 1) :=
    hGcard.trans (by rw [hcardK])
  obtain ⟨G', hG'free, hG'card⟩ := pad_preserves_free hnq' hconn hedge hGfree
  have hle : G'.edgeSet.ncard ≤ exGraph n H := le_exGraph G' hG'free
  have he_ge : (2 ^ j) ^ 4 ≤ exGraph n H := by
    calc (2 ^ j) ^ 4 ≤ (2 ^ j + 1) ^ 2 * ((2 ^ j) ^ 2 + 1) := by nlinarith
      _ = G'.edgeSet.ncard := by rw [hG'card, hGcard']
      _ ≤ exGraph n H := hle
  calc n ^ 4 ≤ (30 * (2 ^ j) ^ 3) ^ 4 := Nat.pow_le_pow_left hn30 4
    _ = 30 ^ 4 * ((2 ^ j) ^ 4) ^ 3 := by ring
    _ ≤ 400 ^ 3 * (exGraph n H) ^ 3 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left he_ge 3)

/-- Helper for Proposition 4.3 (odd prime branch): if `H` is connected with an edge and avoided
by `WGraph (ZMod p)` for all odd primes `p ≥ 3`, then `n^4 ≤ 400^3 * (exGraph n H)^3` for `n ≥ 2000`. -/
lemma exGraph_lower_pow3_of_odd {k : ℕ} (H : SimpleGraph (Fin k))
    (hconn : H.Connected) (hedge : ∃ u v, H.Adj u v)
    (hfree : ∀ (p : ℕ) (hp : Nat.Prime p), 3 ≤ p →
      letI : Fact (Nat.Prime p) := ⟨hp⟩
      ¬ ContainsSubgraph (WGraph (ZMod p)) H)
    {n : ℕ} (hn : 2000 ≤ n) :
    n ^ 4 ≤ 400 ^ 3 * (exGraph n H) ^ 3 := by
  obtain ⟨p, hp_prime, hp3, hnp, hn80⟩ := exists_odd_prime_quadrangle_order hn
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hcardK : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨G, hGfree, hGcard⟩ := WGraph_on_Fin (K := ZMod p) (hfree p hp_prime hp3)
  have hnp' : 2 * (Fintype.card (ZMod p) + 1) * (Fintype.card (ZMod p) ^ 2 + 1) ≤ n := by
    rw [hcardK]; exact hnp
  have hGcard' : G.edgeSet.ncard = (p + 1) ^ 2 * (p ^ 2 + 1) :=
    hGcard.trans (by rw [hcardK])
  obtain ⟨G', hG'free, hG'card⟩ := pad_preserves_free hnp' hconn hedge hGfree
  have hle : G'.edgeSet.ncard ≤ exGraph n H := le_exGraph G' hG'free
  have he_ge : p ^ 4 ≤ exGraph n H := by
    calc p ^ 4 ≤ (p + 1) ^ 2 * (p ^ 2 + 1) := by nlinarith
      _ = G'.edgeSet.ncard := by rw [hG'card, hGcard']
      _ ≤ exGraph n H := hle
  calc n ^ 4 ≤ (80 * p ^ 3) ^ 4 := Nat.pow_le_pow_left hn80 4
    _ = 80 ^ 4 * (p ^ 4) ^ 3 := by ring
    _ ≤ 400 ^ 3 * (exGraph n H) ^ 3 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left he_ge 3)

/-- Proposition 4.3 (integer form): for every `i : FamilyIdx` and every `n ≥ 2000`,
`n ^ 4 ≤ 400 ^ 3 * (exGraph n (familyGraph i)) ^ 3`. -/
theorem exGraph_lower_pow3 (i : FamilyIdx) {n : ℕ} (hn : 2000 ≤ n) :
    n ^ 4 ≤ 400 ^ 3 * (exGraph n (familyGraph i)) ^ 3 := by
  rcases i with ⟨⟩ | ⟨⟩ | q | q
  · exact exGraph_lower_pow3_of_char2 C4 C4_connected (familyGraph_hasEdge (Sum.inl ()))
      (fun _ _ => WGraph_C4_free) hn
  · exact exGraph_lower_pow3_of_char2 C6 C6_connected (familyGraph_hasEdge (Sum.inr (Sum.inl ())))
      (fun _ _ => WGraph_C6_free) hn
  · refine exGraph_lower_pow3_of_char2 (familyGraph (Sum.inr (Sum.inr (Sum.inl q))))
      (familyGraph_props _).1 (familyGraph_hasEdge _) (fun j _ => ?_) hn
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hchar2 : (2 : GaloisField 2 j) = 0 := by
      have := CharP.cast_eq_zero (GaloisField 2 j) 2
      simpa using this
    exact WGraph_J_free_char2 hchar2 q.1 q.2
  · refine exGraph_lower_pow3_of_odd (familyGraph (Sum.inr (Sum.inr (Sum.inr q))))
      (familyGraph_props _).1 (familyGraph_hasEdge _) (fun p hp_prime hp3 => ?_) hn
    haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have hchar_odd : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact WGraph_K_free_odd hchar_odd q.1 q.2

/-- Proposition 4.3 (real-exponent form): for every `i : FamilyIdx` and every `n ≥ 2000`,
`(1 / 400 : ℝ) * n^(4/3) ≤ exGraph n (familyGraph i)`. -/
theorem exGraph_lower_rpow (i : FamilyIdx) {n : ℕ} (hn : 2000 ≤ n) :
    (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (exGraph n (familyGraph i) : ℝ) := by
  have hnat : (n : ℝ) ^ (4 : ℕ) ≤ (400 : ℝ) ^ (3 : ℕ) * (exGraph n (familyGraph i) : ℝ) ^ (3 : ℕ) := by
    exact_mod_cast exGraph_lower_pow3 i hn
  have hpos_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hpos_e : (0 : ℝ) ≤ (exGraph n (familyGraph i) : ℝ) := Nat.cast_nonneg _
  have hpow : ((1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤
      (exGraph n (familyGraph i) : ℝ) ^ (3 : ℕ) := by
    have hlhs : ((1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) =
        (1 / 400 : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((4 : ℝ) / 3)) 3, ← Real.rpow_mul hpos_n]
      norm_num
    rw [hlhs]
    have h400 : (0 : ℝ) < (400 : ℝ) ^ (3 : ℕ) := by positivity
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hpos_e hpow

end LowerBounds

end Erdos575
