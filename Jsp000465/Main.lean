import Jsp000465.Defs
import Jsp000465.UpperBound
import Jsp000465.Quadrangle

/-!
# Disproof of the Erdős–Simonovits Compactness Conjecture (Erdős Problem #575 / `JSP-000465`)

Assembles the extremal upper bound (`UpperBound.lean`) and symplectic generalized quadrangle
lower bounds (`Quadrangle.lean`) to prove the main disproof theorem:

> There exists a finite family `F` of connected bipartite graphs (each containing a cycle)
> such that `ex(n, F) ≤ 64 · n^(21/16)` for all `n`, whereas `ex(n, H) ≥ (1/400) · n^(4/3)`
> for every `H ∈ F` and all `n ≥ 2000`. Consequently, for every `H ∈ F` and every constant `C`,
> `C · ex(n, F) < ex(n, H)` for all sufficiently large `n`, disproving the Erdős–Simonovits
> compactness conjecture.

Mathematical attribution:
- Conjecture: P. Erdős and M. Simonovits (1982).
- Connected bipartite counterexample: internal OpenAI model (2026),
  `ten-proofs-oai.pdf`, Theorem 1.1.
- Clean-room Lean 4.31.0 formalization (with self-contained `2 × 2` symplectic coordinate
  proofs replacing external generalized-quadrangle citations): Lluis Eriksson.
-/

namespace Erdos575

open SimpleGraph

/-- Canonical equivalence indexing `FamilyIdx` by `Fin (Fintype.card FamilyIdx)`. -/
noncomputable def familyEquiv : Fin (Fintype.card FamilyIdx) ≃ FamilyIdx :=
  (Fintype.equivFin FamilyIdx).symm

/-- Number of graphs in our finite counterexample family. -/
noncomputable def counterexampleCount : ℕ := Fintype.card FamilyIdx

/-- Vertex count of each graph in the counterexample family. -/
noncomputable def counterexampleOrder : Fin counterexampleCount → ℕ :=
  fun i => familyOrder (familyEquiv i)

/-- The finite family of connected bipartite graphs (each with a cycle) disproving the
Erdős–Simonovits compactness conjecture. -/
noncomputable def counterexampleFamily :
    ∀ i : Fin counterexampleCount, SimpleGraph (Fin (counterexampleOrder i)) :=
  fun i => familyGraph (familyEquiv i)

lemma counterexampleCount_pos : 0 < counterexampleCount := by
  haveI : Nonempty FamilyIdx := ⟨Sum.inl ()⟩
  exact Fintype.card_pos

lemma counterexampleFamily_props (i : Fin counterexampleCount) :
    (counterexampleFamily i).Connected ∧
    IsBipartite (counterexampleFamily i) ∧
    HasCycle (counterexampleFamily i) :=
  familyGraph_props (familyEquiv i)

/-- Quantitative upper bound for the full finite family: `ex(n, F) ≤ 64 · n^(21/16)`. -/
theorem exFamily_upper_rpow (n : ℕ) :
    (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ) ≤
      64 * (n : ℝ) ^ ((21 : ℝ) / 16) := by
  have hnonneg : (0 : ℝ) ≤ 64 * (n : ℝ) ^ ((21 : ℝ) / 16) := by positivity
  have hle_nat :
      exFamily n counterexampleCount counterexampleOrder counterexampleFamily ≤
        Nat.floor (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) := by
    apply exFamily_le
    intro G hfree
    have hfree' : ∀ j : FamilyIdx, ¬ ContainsSubgraph G (familyGraph j) := by
      intro j
      obtain ⟨i, rfl⟩ := familyEquiv.surjective j
      exact hfree i
    exact Nat.le_floor (edge_bound_rpow G hfree')
  calc (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ)
      ≤ (Nat.floor (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) : ℝ) := by exact_mod_cast hle_nat
    _ ≤ 64 * (n : ℝ) ^ ((21 : ℝ) / 16) := Nat.floor_le hnonneg

/-- Quantitative lower bound for every individual member `H ∈ F`: `ex(n, H) ≥ (1/400) · n^(4/3)`
for all `n ≥ 2000`. -/
theorem exGraph_member_lower_rpow (i : Fin counterexampleCount) {n : ℕ} (hn : 2000 ≤ n) :
    (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (exGraph n (counterexampleFamily i) : ℝ) :=
  exGraph_lower_rpow (familyEquiv i) hn

/-- Quantitative power-gap version of Theorem 1.1 (`JSP-000465` / Erdős Problem #575). -/
theorem erdos_575_power_gap :
    ∃ (m : ℕ) (k : Fin m → ℕ) (H : ∀ i : Fin m, SimpleGraph (Fin (k i))),
      0 < m ∧
      (∀ i : Fin m, (H i).Connected ∧ IsBipartite (H i) ∧ HasCycle (H i)) ∧
      (∀ n : ℕ, (exFamily n m k H : ℝ) ≤ 64 * (n : ℝ) ^ ((21 : ℝ) / 16)) ∧
      (∀ i : Fin m, ∀ n : ℕ, 2000 ≤ n →
        (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (exGraph n (H i) : ℝ)) :=
  ⟨counterexampleCount, counterexampleOrder, counterexampleFamily,
   counterexampleCount_pos, counterexampleFamily_props,
   exFamily_upper_rpow, fun i _ hn => exGraph_member_lower_rpow i hn⟩

/-- **Main Theorem (Disproof of the Erdős–Simonovits Compactness Conjecture — Erdős #575 / `JSP-000465`):**
There exists a finite nonempty family `F` of connected bipartite graphs (each containing a cycle)
such that for every `H ∈ F` and every constant `C : ℝ`, `C · ex(n, F) < ex(n, H)` holds for all
sufficiently large `n`. In particular, no single `H ∈ F` satisfies `ex(n, H) = O(ex(n, F))`. -/
theorem erdos_575_compactness_disproof :
    ∃ (m : ℕ) (k : Fin m → ℕ) (H : ∀ i : Fin m, SimpleGraph (Fin (k i))),
      0 < m ∧
      (∀ i : Fin m, (H i).Connected ∧ IsBipartite (H i) ∧ HasCycle (H i)) ∧
      (∀ i : Fin m, ∀ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        C * (exFamily n m k H : ℝ) < (exGraph n (H i) : ℝ)) ∧
      (¬ ∃ i : Fin m, ∃ C : ℝ, ∀ n : ℕ, (exGraph n (H i) : ℝ) ≤ C * (exFamily n m k H : ℝ)) := by
  refine ⟨counterexampleCount, counterexampleOrder, counterexampleFamily,
    counterexampleCount_pos, counterexampleFamily_props, ?_, ?_⟩
  · intro i C
    let M : ℕ := max 1 (Nat.ceil (max C 0))
    have hCM : C ≤ (M : ℝ) := by
      have h1 : C ≤ max C 0 := le_max_left C 0
      have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max C 0) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : (1 : ℕ) ≤ M := le_max_left 1 _
      exact_mod_cast (by omega : 0 < M)
    refine ⟨max 2000 ((64 * 400 * M) ^ 48 + 1), ?_⟩
    intro n hn
    have hn2000 : 2000 ≤ n := le_trans (le_max_left _ _) hn
    have hnBig : (64 * 400 * M) ^ 48 < n := by
      have := le_trans (le_max_right 2000 _) hn
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
    have hgap : 64 * 400 * (M : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 48) := by
      by_contra hle
      push Not at hle
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 48)) ^ (48 : ℕ) ≤ (64 * 400 * (M : ℝ)) ^ (48 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hle 48
      have hlhs : ((n : ℝ) ^ ((1 : ℝ) / 48)) ^ (48 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
        norm_num
      rw [hlhs] at hpow
      have hlt : (64 * 400 * (M : ℝ)) ^ (48 : ℕ) < (n : ℝ) := by exact_mod_cast hnBig
      linarith
    have hupper := exFamily_upper_rpow n
    have hlower := exGraph_member_lower_rpow i hn2000
    have hex_nonneg : (0 : ℝ) ≤ (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ) :=
      Nat.cast_nonneg _
    have hrpow_add : (n : ℝ) ^ ((21 : ℝ) / 16) * (n : ℝ) ^ ((1 : ℝ) / 48) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hstrict : (M : ℝ) * (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) <
        (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have hmul : (64 * 400 * (M : ℝ)) * (n : ℝ) ^ ((21 : ℝ) / 16) <
          (n : ℝ) ^ ((1 : ℝ) / 48) * (n : ℝ) ^ ((21 : ℝ) / 16) :=
        mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hn_pos _)
      rw [mul_comm ((n : ℝ) ^ ((1 : ℝ) / 48)), hrpow_add] at hmul
      linarith
    calc C * (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ)
        ≤ (M : ℝ) * (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ) :=
          mul_le_mul_of_nonneg_right hCM hex_nonneg
      _ ≤ (M : ℝ) * (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_left hupper (le_of_lt hMpos)
      _ < (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := hstrict
      _ ≤ (exGraph n (counterexampleFamily i) : ℝ) := hlower
  · rintro ⟨i, C, hC⟩
    let M : ℕ := max 1 (Nat.ceil (max C 0))
    have hCM : C ≤ (M : ℝ) := by
      have h1 : C ≤ max C 0 := le_max_left C 0
      have h2 : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max C 0) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have : (1 : ℕ) ≤ M := le_max_left 1 _
      exact_mod_cast (by omega : 0 < M)
    let n : ℕ := max 2000 ((64 * 400 * M) ^ 48 + 1)
    have hn2000 : 2000 ≤ n := le_max_left _ _
    have hnBig : (64 * 400 * M) ^ 48 < n := by
      have : (64 * 400 * M) ^ 48 + 1 ≤ n := le_max_right _ _
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hn_pos
    have hgap : 64 * 400 * (M : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 48) := by
      by_contra hle
      push Not at hle
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 48)) ^ (48 : ℕ) ≤ (64 * 400 * (M : ℝ)) ^ (48 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hle 48
      have hlhs : ((n : ℝ) ^ ((1 : ℝ) / 48)) ^ (48 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nonneg]
        norm_num
      rw [hlhs] at hpow
      have hlt : (64 * 400 * (M : ℝ)) ^ (48 : ℕ) < (n : ℝ) := by exact_mod_cast hnBig
      linarith
    have hupper := exFamily_upper_rpow n
    have hlower := exGraph_member_lower_rpow i hn2000
    have hex_nonneg : (0 : ℝ) ≤ (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ) :=
      Nat.cast_nonneg _
    have hrpow_add : (n : ℝ) ^ ((21 : ℝ) / 16) * (n : ℝ) ^ ((1 : ℝ) / 48) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hstrict : (M : ℝ) * (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) <
        (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := by
      have hmul : (64 * 400 * (M : ℝ)) * (n : ℝ) ^ ((21 : ℝ) / 16) <
          (n : ℝ) ^ ((1 : ℝ) / 48) * (n : ℝ) ^ ((21 : ℝ) / 16) :=
        mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hn_pos _)
      rw [mul_comm ((n : ℝ) ^ ((1 : ℝ) / 48)), hrpow_add] at hmul
      linarith
    have hle_C := hC n
    have hcontra : C * (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ) <
        (exGraph n (counterexampleFamily i) : ℝ) :=
      calc C * (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ)
          ≤ (M : ℝ) * (exFamily n counterexampleCount counterexampleOrder counterexampleFamily : ℝ) :=
            mul_le_mul_of_nonneg_right hCM hex_nonneg
        _ ≤ (M : ℝ) * (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) :=
            mul_le_mul_of_nonneg_left hupper (le_of_lt hMpos)
        _ < (1 / 400 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) := hstrict
        _ ≤ (exGraph n (counterexampleFamily i) : ℝ) := hlower
    linarith

end Erdos575
