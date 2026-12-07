import Jsp000465.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Extremal Upper Bound `ex(n, F) = O(n^(21/16))` for Erdős Problem #575 (`JSP-000465`)

Implements Section 3 (Lemmas 3.1, 3.2, 3.3, Proposition 3.4) of the counterexample to the
Erdős–Simonovits compactness conjecture in pure `ℕ` arithmetic, yielding:
- `(G.edgeFinset.card) ^ 16 ≤ 64 ^ 16 * n ^ 21` for every `F`-free graph `G` on `Fin n`,
- `(exFamily n ... : ℝ) ≤ 64 * (n : ℝ) ^ ((21 : ℝ) / 16)`.
-/

namespace Erdos575

open SimpleGraph Finset

section PureNatHelpers

/-- Elementary cubic inequality in `ℕ`: `3 a b c ≤ a^3 + b^3 + c^3`. -/
lemma three_mul_le_sum_cubes (a b c : ℕ) :
    3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((c : ℤ) - a)]

/-- Cubic power-mean inequality in `ℕ`: `(∑ i ∈ s, f i)^3 ≤ s.card^2 * ∑ i ∈ s, (f i)^3`. -/
lemma sum_cube_le_card_sq_mul_sum_cubes {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 3 ≤ s.card ^ 2 * ∑ i ∈ s, f i ^ 3 := by
  have h1 : 3 * (∑ i ∈ s, f i) ^ 3 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3 * (f i * f j * f k) := by
    have hexp : (∑ i ∈ s, f i) ^ 3 = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, f i * f j * f k := by
      rw [pow_three]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3 * (f i * f j * f k) ≤
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (f i ^ 3 + f j ^ 3 + f k ^ 3) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
      three_mul_le_sum_cubes (f i) (f j) (f k)
  have h3 : ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, (f i ^ 3 + f j ^ 3 + f k ^ 3) =
      3 * (s.card ^ 2 * ∑ i ∈ s, f i ^ 3) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    simp_rw [← Finset.mul_sum, ← mul_assoc, ← sq]
    ring
  omega

/-- For every `t : ℕ`, `(t - 2)^3 ≤ 6 * Nat.choose t 3`. -/
lemma sub_two_cube_le_six_mul_choose_three (t : ℕ) :
    (t - 2) ^ 3 ≤ 6 * Nat.choose t 3 := by
  have hmul : 6 * Nat.choose t 3 = t * (t - 1) * (t - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose t 3
    simp [Nat.descFactorial_succ, Nat.factorial] at h
    linarith
  rw [hmul]
  rcases lt_or_ge t 2 with ht | ht
  · have : t - 2 = 0 := by omega
    simp [this]
  · have h1 : t - 2 ≤ t := by omega
    have h2 : t - 2 ≤ t - 1 := by omega
    have h3 : (t - 2) * (t - 2) ≤ t * (t - 1) := Nat.mul_le_mul h1 h2
    calc (t - 2) ^ 3 = (t - 2) * (t - 2) * (t - 2) := by ring
      _ ≤ t * (t - 1) * (t - 2) := Nat.mul_le_mul_right (t - 2) h3

/-- Number of ordered triples of distinct elements from a 3-element finset is `6`. -/
lemma card_perms_of_card_three {α : Type*} [DecidableEq α] {T : Finset α} (hT : T.card = 3) :
    ((((T ×ˢ T) ×ˢ T).filter (fun q => q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2)).image
      (fun q => (q.1.1, q.1.2, q.2))).card = 6 := by
  have heq : ((((T ×ˢ T) ×ˢ T).filter (fun q => q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2)).image
      (fun q => (q.1.1, q.1.2, q.2))) =
      T.biUnion (fun x => (T.erase x).biUnion (fun y => ((T.erase x).erase y).image (fun z => (x, y, z)))) := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨x', y'⟩, z'⟩, ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hxz, hyz⟩, hx', hy', hz'⟩
      dsimp only at *
      rw [hx'] at hx hxy hxz; rw [hy'] at hy hxy hyz; rw [hz'] at hz hxz hyz
      exact ⟨x, hx, y, ⟨Ne.symm hxy, hy⟩, z, ⟨Ne.symm hyz, Ne.symm hxz, hz⟩, rfl, rfl, rfl⟩
    · rintro ⟨x', hx', y', ⟨hyx, hy'⟩, z', ⟨hzy, hzx, hz'⟩, hx, hy, hz⟩
      rw [hx] at hx' hyx hzx; rw [hy] at hy' hyx hzy; rw [hz] at hz' hzx hzy
      exact ⟨((x, y), z), ⟨⟨⟨hx', hy'⟩, hz'⟩, Ne.symm hyx, Ne.symm hzx, Ne.symm hzy⟩, rfl, rfl, rfl⟩
  rw [heq, Finset.card_biUnion]
  · have hsum : ∑ x ∈ T, ((T.erase x).biUnion (fun y => ((T.erase x).erase y).image (fun z => (x, y, z)))).card =
        ∑ _x ∈ T, 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.card_biUnion]
      · have hsum2 : ∑ y ∈ T.erase x, (((T.erase x).erase y).image (fun z => (x, y, z))).card =
            ∑ _y ∈ T.erase x, 1 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.card_image_of_injective _ (fun z₁ z₂ h => by simpa using h)]
          have h1 : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hT]
          rw [Finset.card_erase_of_mem hy, h1]
        rw [hsum2, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, hT]
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
        exact hne (by simp at h; exact h.1.symm)
    rw [hsum, Finset.sum_const, smul_eq_mul, hT]
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, h1⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, h2⟩
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hne (by simp at h; exact h.1.symm)

end PureNatHelpers

section BipartitePruning

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut subgraph of `G` induced by a 2-coloring `c : V → Bool`. -/
def cutGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

instance cutGraph_decidableRel (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) :
    DecidableRel (cutGraph G c).Adj :=
  fun u v => by unfold cutGraph; dsimp; infer_instance

/-- Max-cut lemma: every finite graph admits a 2-coloring whose bipartite cut subgraph contains
at least half of the edges. -/
lemma exists_bipartite_subgraph_half_edges (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Bool, G.edgeFinset.card ≤ 2 * (cutGraph G c).edgeFinset.card := by
  classical
  have hne : (Finset.univ : Finset (V → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨c, _, hcmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V → Bool))
      (fun c => (cutGraph G c).edgeFinset.card) hne
  refine ⟨c, ?_⟩
  have hdeg : ∀ v : V, G.degree v ≤ 2 * (cutGraph G c).degree v := by
    intro v
    let c' : V → Bool := Function.update c v (!(c v))
    have hle : (cutGraph G c').edgeFinset.card ≤ (cutGraph G c).edgeFinset.card :=
      hcmax c' (Finset.mem_univ c')
    let A := G.neighborFinset v
    let Acut := A.filter (fun w => c v ≠ c w)
    let Amono := A.filter (fun w => c v = c w)
    have hdisj : Disjoint Acut Amono := by
      rw [Finset.disjoint_filter]
      intro w _ h1 h2; exact h1 h2
    have hunion : Acut ∪ Amono = A := by
      ext w
      simp only [Acut, Amono, Finset.mem_union, Finset.mem_filter]
      tauto
    have hAcard : A.card = Acut.card + Amono.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcut_deg : (cutGraph G c).degree v = Acut.card := by
      rw [← card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [A, Acut, cutGraph]
    -- Compare edges of `cutGraph G c` and `cutGraph G c'` by splitting on incidence with `v`.
    let Eother := (cutGraph G c).edgeFinset.filter (fun e => v ∉ e)
    let Einc := (cutGraph G c).edgeFinset.filter (fun e => v ∈ e)
    let Eother' := (cutGraph G c').edgeFinset.filter (fun e => v ∉ e)
    let Einc' := (cutGraph G c').edgeFinset.filter (fun e => v ∈ e)
    have hEother_eq : Eother' = Eother := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Eother', Eother, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
          Sym2.mem_iff, not_or, cutGraph]
        constructor
        · rintro ⟨⟨hxy, hcxy⟩, hvx, hvy⟩
          have hcx : c' x = c x := Function.update_of_ne (Ne.symm hvx) _ _
          have hcy : c' y = c y := Function.update_of_ne (Ne.symm hvy) _ _
          exact ⟨⟨hxy, by rwa [← hcx, ← hcy]⟩, hvx, hvy⟩
        · rintro ⟨⟨hxy, hcxy⟩, hvx, hvy⟩
          have hcx : c' x = c x := Function.update_of_ne (Ne.symm hvx) _ _
          have hcy : c' y = c y := Function.update_of_ne (Ne.symm hvy) _ _
          exact ⟨⟨hxy, by rwa [hcx, hcy]⟩, hvx, hvy⟩
    have hEinc_card : Einc.card = Acut.card := by
      have himg : Einc = Acut.image (fun w => s(v, w)) := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Einc, Acut, A, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
            Finset.mem_image, mem_neighborFinset, Sym2.mem_iff, cutGraph]
          constructor
          · rintro ⟨⟨hxy, hcol⟩, rfl | rfl⟩
            · exact ⟨y, ⟨hxy, hcol⟩, rfl⟩
            · exact ⟨x, ⟨G.symm.symm _ _ hxy, hcol.symm⟩, Sym2.eq_swap⟩
          · rintro ⟨w, ⟨hvw, hcol⟩, heq⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hvw, hcol⟩, Or.inl rfl⟩
            · exact ⟨⟨G.symm.symm _ _ hvw, hcol.symm⟩, Or.inr rfl⟩
      rw [himg, Finset.card_image_of_injective]
      intro w₁ w₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · rw [← h1, h2]
    have hEinc'_card : Einc'.card = Amono.card := by
      have himg : Einc' = Amono.image (fun w => s(v, w)) := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Einc', Amono, A, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
            Finset.mem_image, mem_neighborFinset, Sym2.mem_iff, cutGraph]
          constructor
          · rintro ⟨⟨hxy, hcol⟩, rfl | rfl⟩
            · have hne : y ≠ v := (G.ne_of_adj hxy).symm
              have hcv : c' v = !(c v) := Function.update_self v _ c
              have hcy : c' y = c y := Function.update_of_ne hne _ c
              rw [hcv, hcy] at hcol
              refine ⟨y, ⟨hxy, ?_⟩, rfl⟩
              cases h1 : c v <;> cases h2 : c y <;> simp [h1, h2] at hcol ⊢
            · have hne : x ≠ v := G.ne_of_adj hxy
              have hcv : c' v = !(c v) := Function.update_self v _ c
              have hcx : c' x = c x := Function.update_of_ne hne _ c
              rw [hcx, hcv] at hcol
              refine ⟨x, ⟨G.symm.symm _ _ hxy, ?_⟩, Sym2.eq_swap⟩
              cases h1 : c v <;> cases h2 : c x <;> simp [h1, h2] at hcol ⊢
          · rintro ⟨w, ⟨hvw, hcol⟩, heq⟩
            have hne : w ≠ v := (G.ne_of_adj hvw).symm
            have hcv : c' v = !(c v) := Function.update_self v _ c
            have hcw : c' w = c w := Function.update_of_ne hne _ c
            have hcol' : c' v ≠ c' w := by
              rw [hcv, hcw, ← hcol]; cases c v <;> decide
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hvw, hcol'⟩, Or.inl rfl⟩
            · exact ⟨⟨G.symm.symm _ _ hvw, hcol'.symm⟩, Or.inr rfl⟩
      rw [himg, Finset.card_image_of_injective]
      intro w₁ w₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · rw [← h1, h2]
    have hsplit : (cutGraph G c).edgeFinset.card = Einc.card + Eother.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun e => v ∈ e)]
    have hsplit' : (cutGraph G c').edgeFinset.card = Einc'.card + Eother'.card := by
      rw [← Finset.card_filter_add_card_filter_not (fun e => v ∈ e)]
    rw [hsplit, hsplit', hEother_eq, hEinc_card, hEinc'_card] at hle
    have hAdeg : G.degree v = A.card := (card_neighborFinset_eq_degree G v).symm
    omega
  have hsum : ∑ v : V, G.degree v ≤ ∑ v : V, 2 * (cutGraph G c).degree v :=
    Finset.sum_le_sum fun v _ => hdeg v
  rw [← Finset.mul_sum, sum_degrees_eq_twice_card_edges, sum_degrees_eq_twice_card_edges] at hsum
  omega

/-- Minimum-degree pruning: any graph with `e(G) > t * |V|` contains a nonempty induced subgraph
with minimum degree `≥ t + 1`. -/
lemma exists_induced_min_degree (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (hgt : t * Fintype.card V < G.edgeFinset.card) :
    ∃ A : Finset V, A.Nonempty ∧
      ∀ v : A, t + 1 ≤ (G.induce (A : Set V)).degree v := by
  classical
  let P : Finset V → Prop := fun A => t * A.card < (G.induce (A : Set V)).edgeFinset.card
  have hex : ∃ A : Finset V, P A := by
    refine ⟨Finset.univ, ?_⟩
    have hcard : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card = G.edgeFinset.card := by
      let emb : ((Finset.univ : Finset V) : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have himg : G.edgeFinset =
          (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.image (Sym2.map emb) := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
          constructor
          · intro hxy
            exact ⟨s(⟨x, Finset.mem_univ x⟩, ⟨y, Finset.mem_univ y⟩), hxy, by simp [emb]⟩
          · rintro ⟨e₀, he₀, heq⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact G.symm.symm _ _ he₀
      rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective emb.injective)]
    simpa [P, Finset.card_univ, hcard] using hgt
  let S := (Finset.univ : Finset (Finset V)).filter P
  have hSne : S.Nonempty := by
    rcases hex with ⟨A, hA⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩⟩
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image S Finset.card hSne
  have hPA : P A := (Finset.mem_filter.mp hAmem).2
  have hAne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ x _ => exact False.elim (Finset.notMem_empty x.1 x.2)
    have hcard0 : (G.induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 := by rw [hempty]; rfl
    simp [P, hcard0] at hPA
  refine ⟨A, hAne, ?_⟩
  intro v
  let A' := A.erase v.1
  have hA'card : A'.card + 1 = A.card := Finset.card_erase_add_one v.2
  have hnotP : ¬ P A' := by
    intro hPA'
    have hle := hAmin A' (Finset.mem_filter.mpr ⟨Finset.mem_univ A', hPA'⟩)
    omega
  have hleA' : (G.induce (A' : Set V)).edgeFinset.card ≤ t * A'.card := by
    simp only [P, not_lt] at hnotP
    exact hnotP
  -- Edge deletion identity: `e(G[A]) = e(G[A \ {v}]) + deg_{G[A]}(v)`.
  have hsplit : (G.induce (A : Set V)).edgeFinset.card =
      (G.induce (A' : Set V)).edgeFinset.card + (G.induce (A : Set V)).degree v := by
    let B := G.induce (A : Set V)
    let Einc := B.edgeFinset.filter (fun e => v ∈ e)
    let Enon := B.edgeFinset.filter (fun e => v ∉ e)
    have hsum : B.edgeFinset.card = Enon.card + Einc.card := by
      rw [add_comm, ← Finset.card_filter_add_card_filter_not (fun e => v ∈ e)]
    have hEinc : Einc.card = B.degree v := by
      rw [← card_neighborFinset_eq_degree]
      have himg : Einc = (B.neighborFinset v).image (fun w => s(v, w)) := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Einc, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mem_image,
            mem_neighborFinset, Sym2.mem_iff]
          constructor
          · rintro ⟨hxy, rfl | rfl⟩
            · exact ⟨y, hxy, rfl⟩
            · exact ⟨x, B.symm.symm _ _ hxy, Sym2.eq_swap⟩
          · rintro ⟨w, hvw, heq⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hvw, Or.inl rfl⟩
            · exact ⟨B.symm.symm _ _ hvw, Or.inr rfl⟩
      rw [himg, Finset.card_image_of_injective]
      intro w₁ w₂ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · rw [← h1, h2]
    have hEnon : Enon.card = (G.induce (A' : Set V)).edgeFinset.card := by
      let emb : A' ↪ A :=
        ⟨fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩,
         fun x y h => by ext; exact congrArg (Subtype.val (p := fun z => z ∈ A)) h⟩
      have himg : Enon =
          (G.induce (A' : Set V)).edgeFinset.image (Sym2.map emb) := by
        ext e
        induction e using Sym2.ind with
        | _ x y =>
          simp only [Enon, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Finset.mem_image,
            Sym2.mem_iff, not_or]
          constructor
          · rintro ⟨hxy, hvx, hvy⟩
            have hx' : x.1 ∈ A' := Finset.mem_erase.mpr ⟨fun h => hvx (Subtype.ext h.symm), x.2⟩
            have hy' : y.1 ∈ A' := Finset.mem_erase.mpr ⟨fun h => hvy (Subtype.ext h.symm), y.2⟩
            exact ⟨s(⟨x.1, hx'⟩, ⟨y.1, hy'⟩), hxy, by simp [emb]⟩
          · rintro ⟨e₀, he₀, heq⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              have hav : v ≠ emb a := fun h =>
                (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h.symm)
              have hbv : v ≠ emb b := fun h =>
                (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h.symm)
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨he₀, hav, hbv⟩
              · exact ⟨G.symm.symm _ _ he₀, hbv, hav⟩
      rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective emb.injective)]
    rw [hsum, hEinc, hEnon]
  dsimp only [P] at hPA
  have hmul : t * A.card = t * A'.card + t := by rw [← hA'card, Nat.mul_add, Nat.mul_one]
  omega

end BipartitePruning

section CoreAnalysis

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]
variable (c : V → Bool)

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
/-- Helper: build a `C4` embedding from 4 distinct vertices forming a 4-cycle. -/
lemma contains_C4_of_four {a b x y : V}
    (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y) (hxy : x ≠ y)
    (e1 : B.Adj a x) (e2 : B.Adj x b) (e3 : B.Adj b y) (e4 : B.Adj y a) :
    ContainsSubgraph B C4 := by
  let f : Fin 4 → V
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => x
    | ⟨2, _⟩ => b
    | ⟨3, _⟩ => y
  have hinj : Function.Injective f := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [f] at h ⊢
    all_goals first | exact hab h | exact hab h.symm | exact hax h | exact hax h.symm
                    | exact hay h | exact hay h.symm | exact hbx h | exact hbx h.symm
                    | exact hby h | exact hby h.symm | exact hxy h | exact hxy h.symm
  refine ⟨⟨f, hinj⟩, fun u v huv => ?_⟩
  fin_cases u <;> fin_cases v <;> simp [C4] at huv <;> simp [f]
  all_goals first | exact e1 | exact B.symm.symm _ _ e1 | exact e2 | exact B.symm.symm _ _ e2
                  | exact e3 | exact B.symm.symm _ _ e3 | exact e4 | exact B.symm.symm _ _ e4

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
/-- Helper: build a `C6` embedding from 6 vertices forming a 6-cycle on a properly 2-colored graph
(only distinctness within each color class is needed). -/
lemma contains_C6_of_bipartite_six
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    {u₀ u₁ u₂ w₀ w₁ w₂ : V}
    (hu01 : u₀ ≠ u₁) (hu12 : u₁ ≠ u₂) (hu20 : u₂ ≠ u₀)
    (hw01 : w₀ ≠ w₁) (hw12 : w₁ ≠ w₂) (hw20 : w₂ ≠ w₀)
    (e0 : B.Adj u₀ w₀) (e1 : B.Adj w₀ u₁)
    (e2 : B.Adj u₁ w₁) (e3 : B.Adj w₁ u₂)
    (e4 : B.Adj u₂ w₂) (e5 : B.Adj w₂ u₀) :
    ContainsSubgraph B C6 := by
  have hcol_w0 : c w₀ ≠ c u₀ := (hc _ _ e0).symm
  have hcol_u1 : c u₁ = c u₀ := by
    have h1 := hc _ _ e0; have h2 := hc _ _ e1
    cases hc0 : c u₀ <;> cases hw : c w₀ <;> cases hu : c u₁ <;> simp_all
  have hcol_w1 : c w₁ ≠ c u₀ := by rw [← hcol_u1]; exact (hc _ _ e2).symm
  have hcol_u2 : c u₂ = c u₀ := by
    have h1 := hc _ _ e2; have h2 := hc _ _ e3; rw [hcol_u1] at h1
    cases hc0 : c u₀ <;> cases hw : c w₁ <;> cases hu : c u₂ <;> simp_all
  have hcol_w2 : c w₂ ≠ c u₀ := by rw [← hcol_u2]; exact (hc _ _ e4).symm
  let f : Fin 6 → V
    | ⟨0, _⟩ => u₀
    | ⟨1, _⟩ => w₀
    | ⟨2, _⟩ => u₁
    | ⟨3, _⟩ => w₁
    | ⟨4, _⟩ => u₂
    | ⟨5, _⟩ => w₂
  have hinj : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
    all_goals first
      | exact hu01 h | exact hu01 h.symm | exact hu12 h | exact hu12 h.symm
      | exact hu20 h | exact hu20 h.symm | exact hw01 h | exact hw01 h.symm
      | exact hw12 h | exact hw12 h.symm | exact hw20 h | exact hw20 h.symm
      | (have := congrArg c h; simp_all)
  refine ⟨⟨f, hinj⟩, fun a b hab => ?_⟩
  fin_cases a <;> fin_cases b <;> simp [C6] at hab <;> simp [f]
  all_goals first | exact e0 | exact B.symm.symm _ _ e0 | exact e1 | exact B.symm.symm _ _ e1
                  | exact e2 | exact B.symm.symm _ _ e2 | exact e3 | exact B.symm.symm _ _ e3
                  | exact e4 | exact B.symm.symm _ _ e4 | exact e5 | exact B.symm.symm _ _ e5

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
/-- Lemma 3.1(1a): in a `C4`-free bipartite graph, distinct vertices have at most one common
neighbor. -/
lemma common_nbr_unique
    (_hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    {u v w₁ w₂ : V} (huv : u ≠ v)
    (hu1 : B.Adj u w₁) (hv1 : B.Adj v w₁)
    (hu2 : B.Adj u w₂) (hv2 : B.Adj v w₂) :
    w₁ = w₂ := by
  by_contra hw
  have huw1 : u ≠ w₁ := B.ne_of_adj hu1
  have huw2 : u ≠ w₂ := B.ne_of_adj hu2
  have hvw1 : v ≠ w₁ := B.ne_of_adj hv1
  have hvw2 : v ≠ w₂ := B.ne_of_adj hv2
  exact hC4 (contains_C4_of_four B huv huw1 huw2 hvw1 hvw2 hw hu1 (B.symm.symm _ _ hv1) hv2 (B.symm.symm _ _ hu2))

omit [Fintype V] [DecidableRel B.Adj] in
/-- Lemma 3.1(1b): in a `{C4, C6}`-free bipartite graph, any three pairwise distinct vertices
with pairwise common neighbors must share the SAME common neighbor. -/
lemma triangle_common_nbr_eq
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    (hC6 : ¬ ContainsSubgraph B C6)
    {u₀ u₁ u₂ w₀ w₁ w₂ : V}
    (hu01 : u₀ ≠ u₁) (hu12 : u₁ ≠ u₂) (hu20 : u₂ ≠ u₀)
    (e0 : B.Adj u₀ w₀) (e1 : B.Adj w₀ u₁)
    (e2 : B.Adj u₁ w₁) (e3 : B.Adj w₁ u₂)
    (e4 : B.Adj u₂ w₂) (e5 : B.Adj w₂ u₀) :
    w₀ = w₁ ∧ w₁ = w₂ := by
  have h01 : w₀ = w₁ := by
    by_contra hne01
    have h12 : w₁ ≠ w₂ := by
      rintro rfl
      exact hne01 (common_nbr_unique B c hc hC4 hu01 e0 (B.symm.symm _ _ e1) (B.symm.symm _ _ e5) e2)
    have h20 : w₂ ≠ w₀ := by
      rintro rfl
      exact hne01 (common_nbr_unique B c hc hC4 hu12 (B.symm.symm _ _ e1) e4 e2 (B.symm.symm _ _ e3))
    exact hC6 (contains_C6_of_bipartite_six B c hc hu01 hu12 hu20 hne01 h12 h20
      e0 e1 e2 e3 e4 e5)
  subst h01
  refine ⟨rfl, ?_⟩
  exact common_nbr_unique B c hc hC4 hu20 (B.symm.symm _ _ e3) e0 e4 (B.symm.symm _ _ e5)

/-- Lemma 3.3 (max degree bound): if every vertex has degree `≥ d` and `B` is `{C4, C6}`-free
bipartite, then `B.degree v * (d - 1)^2 ≤ Fintype.card V` for every `v`. -/
lemma degree_mul_sq_le_card
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    (hC6 : ¬ ContainsSubgraph B C6)
    {d : ℕ} (hdeg : ∀ x : V, d ≤ B.degree x) (v : V) :
    B.degree v * (d - 1) ^ 2 ≤ Fintype.card V := by
  classical
  let W := (B.neighborFinset v).biUnion fun a =>
    ((B.neighborFinset a).erase v).biUnion fun b =>
      ((B.neighborFinset b).erase a).image fun w => (a, b, w)
  -- Each triple `(a, b, w) ∈ W` has distinct endpoint `w`.
  have hWcard : B.degree v * (d - 1) ^ 2 ≤ W.card := by
    have h1 : W.card = ∑ a ∈ B.neighborFinset v,
        ∑ b ∈ (B.neighborFinset a).erase v, ((B.neighborFinset b).erase a).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.card_image_of_injective]
          intro w₁ w₂ h; simpa using h
        · intro b₁ _ b₂ _ hb
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
          exact hb (by simp at h; exact h.1.symm)
      · intro a₁ _ a₂ _ ha
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, h1⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, h2⟩
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact ha (by simp at h; exact h.1.symm)
    rw [h1]
    calc B.degree v * (d - 1) ^ 2
        = ∑ _a ∈ B.neighborFinset v, (d - 1) * (d - 1) := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul, sq]
      _ ≤ ∑ a ∈ B.neighborFinset v, ∑ b ∈ (B.neighborFinset a).erase v,
            ((B.neighborFinset b).erase a).card := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hba : d - 1 ≤ ((B.neighborFinset a).erase v).card := by
            have h1 := Finset.card_erase_le (s := B.neighborFinset a) (a := v)
            have hmem : v ∈ B.neighborFinset a :=
              (mem_neighborFinset B a v).mpr (B.symm.symm _ _ ((mem_neighborFinset B v a).mp ha))
            have h2 := Finset.card_erase_add_one hmem
            have h3 := hdeg a
            rw [← card_neighborFinset_eq_degree] at h3
            omega
          calc (d - 1) * (d - 1)
              ≤ ((B.neighborFinset a).erase v).card * (d - 1) := Nat.mul_le_mul_right _ hba
            _ = ∑ _b ∈ (B.neighborFinset a).erase v, (d - 1) := by
                  rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ b ∈ (B.neighborFinset a).erase v, ((B.neighborFinset b).erase a).card := by
                  refine Finset.sum_le_sum fun b hb => ?_
                  have hba' : B.Adj a b :=
                    (mem_neighborFinset B a b).mp (Finset.mem_of_mem_erase hb)
                  have hmem : a ∈ B.neighborFinset b :=
                    (mem_neighborFinset B b a).mpr (B.symm.symm _ _ hba')
                  have h2 := Finset.card_erase_add_one hmem
                  have h3 := hdeg b
                  rw [← card_neighborFinset_eq_degree] at h3
                  omega
  have hinj : Set.InjOn (fun x : V × V × V => x.2.2) (W : Set (V × V × V)) := by
    rintro ⟨a₁, b₁, w₁⟩ h1 ⟨a₂, b₂, w₂⟩ h2 hw
    dsimp only at hw
    subst hw
    simp only [W, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      mem_neighborFinset] at h1 h2
    rcases h1 with ⟨a₁', ha1, b₁', ⟨hb1v, hb1⟩, w₁', ⟨hw1a, hw1⟩, hmk1⟩
    rcases h2 with ⟨a₂', ha2, b₂', ⟨hb2v, hb2⟩, w₂', ⟨hw2a, hw2⟩, hmk2⟩
    rcases Prod.mk.inj hmk1 with ⟨rfl, hmk1'⟩
    rcases Prod.mk.inj hmk1' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hmk2 with ⟨rfl, hmk2'⟩
    rcases Prod.mk.inj hmk2' with ⟨rfl, hw_eq⟩
    subst hw_eq
    have hb_eq : b₁' = b₂' := by
      by_contra hbne
      by_cases haeq : a₁' = a₂'
      · subst haeq
        exact hw1a (common_nbr_unique B c hc hC4 hbne (B.symm.symm _ _ hb1) (B.symm.symm _ _ hb2) hw1 hw2).symm
      · have hw1a2 : w₂' ≠ a₂' := by
          rintro rfl
          exact haeq (common_nbr_unique B c hc hC4 hb1v.symm ha1 (B.symm.symm _ _ hb1) ha2 hw1)
        exact hC6 (contains_C6_of_bipartite_six B c hc hb1v.symm hbne hb2v hw1a.symm hw1a2 (Ne.symm haeq)
          ha1 hb1 hw1 (B.symm.symm _ _ hw2) (B.symm.symm _ _ hb2) (B.symm.symm _ _ ha2))
    subst hb_eq
    have ha_eq : a₁' = a₂' :=
      common_nbr_unique B c hc hC4 hb1v.symm ha1 (B.symm.symm _ _ hb1) ha2 (B.symm.symm _ _ hb2)
    subst ha_eq
    rfl
  calc B.degree v * (d - 1) ^ 2 ≤ W.card := hWcard
    _ = (W.image (fun x => x.2.2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Codegree relation `u ∼ v`: distinct vertices sharing a common neighbor in `B`. -/
def rel (u v : V) : Prop :=
  u ≠ v ∧ ∃ w : V, B.Adj u w ∧ B.Adj v w

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
lemma rel_symm {u v : V} (h : rel B u v) : rel B v u :=
  ⟨h.1.symm, let ⟨w, hu, hv⟩ := h.2; ⟨w, hv, hu⟩⟩

/-- Canonical common neighbor of two `rel`-related vertices. -/
noncomputable def commonNbr {u v : V} (h : rel B u v) : V :=
  Classical.choose h.2

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
lemma commonNbr_adj_left {u v : V} (h : rel B u v) : B.Adj u (commonNbr B h) :=
  (Classical.choose_spec h.2).1

omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
lemma commonNbr_adj_right {u v : V} (h : rel B u v) : B.Adj v (commonNbr B h) :=
  (Classical.choose_spec h.2).2

omit [Fintype V] [DecidableRel B.Adj] in
/-- Lemma 3.1(3): for distinct non-`rel` vertices `u, v`, the set of common `rel`-neighbors `Z_uv`
is `rel`-independent. -/
lemma Z_rel_indep
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    (hC6 : ¬ ContainsSubgraph B C6)
    {u v w₁ w₂ : V} (huv : u ≠ v) (hnrel : ¬ rel B u v)
    (h1u : rel B w₁ u) (h1v : rel B w₁ v)
    (h2u : rel B w₂ u) (h2v : rel B w₂ v) :
    ¬ rel B w₁ w₂ := by
  intro h12
  obtain ⟨a, ha1, ha2⟩ := h12.2
  obtain ⟨b₁, hb1w, hb1u⟩ := h1u.2
  obtain ⟨b₂, hb2w, hb2u⟩ := h2u.2
  obtain ⟨c₁, hc1w, hc1v⟩ := h1v.2
  obtain ⟨c₂, hc2w, hc2v⟩ := h2v.2
  have hu_tri := triangle_common_nbr_eq B c hc hC4 hC6 h12.1 h2u.1 h1u.1.symm
    ha1 (B.symm.symm _ _ ha2) hb2w (B.symm.symm _ _ hb2u) hb1u (B.symm.symm _ _ hb1w)
  have hv_tri := triangle_common_nbr_eq B c hc hC4 hC6 h12.1 h2v.1 h1v.1.symm
    ha1 (B.symm.symm _ _ ha2) hc2w (B.symm.symm _ _ hc2v) hc1v (B.symm.symm _ _ hc1w)
  have hua : B.Adj u a := by rw [hu_tri.1, hu_tri.2]; exact hb1u
  have hva : B.Adj v a := by rw [hv_tri.1, hv_tri.2]; exact hc1v
  exact hnrel ⟨huv, a, hua, hva⟩

omit [Fintype V] [DecidableRel B.Adj] in
/-- Embedding `S2` into `B` from a `rel`-independent triple `t₀, t₁, t₂` and two distinct
common `rel`-neighbors `x₀, x₁`. -/
lemma embed_S2
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    (hC6 : ¬ ContainsSubgraph B C6)
    {side : Bool}
    {t : Fin 3 → V} {x : Fin 2 → V}
    (ht_col : ∀ i, c (t i) = side)
    (ht_inj : Function.Injective t)
    (ht_indep : ∀ i j, i ≠ j → ¬ rel B (t i) (t j))
    (hx_inj : Function.Injective x)
    (hrel : ∀ (i : Fin 3) (j : Fin 2), rel B (t i) (x j)) :
    ∃ f : Fin 11 ↪ V,
      (∀ a b, S2.Adj a b → B.Adj (f a) (f b)) ∧
      (∀ i : Fin 3, f ⟨i.val, by omega⟩ = t i) ∧
      (∀ j : Fin 2, f ⟨3 + j.val, by omega⟩ = x j) ∧
      (∀ a : Fin 11, c (f a) = if a.val < 5 then side else !side) := by
  classical
  have hx_col : ∀ j : Fin 2, c (x j) = side := by
    intro j
    have h0 := hrel 0 j
    have h1 := hc _ _ (commonNbr_adj_left B h0)
    have h2 := hc _ _ (commonNbr_adj_right B h0)
    rw [ht_col 0] at h1
    cases hside : side <;> cases hw : c (commonNbr B h0) <;> cases hxj : c (x j) <;> simp_all
  have hx_indep : ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → ¬ rel B (x j₁) (x j₂) := by
    intro j₁ j₂ hne
    exact Z_rel_indep B c hc hC4 hC6 (ht_inj.ne (by decide : (0 : Fin 3) ≠ 1))
      (ht_indep 0 1 (by decide)) (rel_symm B (hrel 0 j₁)) (rel_symm B (hrel 1 j₁))
      (rel_symm B (hrel 0 j₂)) (rel_symm B (hrel 1 j₂))
  let w : Fin 3 → Fin 2 → V := fun i j => commonNbr B (hrel i j)
  have hw_col : ∀ i j, c (w i j) = !side := by
    intro i j
    have h1 := hc _ _ (commonNbr_adj_left B (hrel i j))
    rw [ht_col i] at h1
    change c (commonNbr B (hrel i j)) = !side
    cases hside : side <;> cases hwc : c (commonNbr B (hrel i j)) <;> simp_all
  have hw_inj : ∀ i₁ j₁ i₂ j₂, w i₁ j₁ = w i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have h1 : B.Adj (t i₁) (w i₁ j₁) := commonNbr_adj_left B (hrel i₁ j₁)
      have h2 : B.Adj (t i₂) (w i₂ j₂) := commonNbr_adj_left B (hrel i₂ j₂)
      rw [← h] at h2
      exact ht_indep i₁ i₂ hne ⟨ht_inj.ne hne, w i₁ j₁, h1, h2⟩
    subst hi
    refine ⟨rfl, ?_⟩
    by_contra hne
    have h1 : B.Adj (x j₁) (w i₁ j₁) := commonNbr_adj_right B (hrel i₁ j₁)
    have h2 : B.Adj (x j₂) (w i₁ j₂) := commonNbr_adj_right B (hrel i₁ j₂)
    rw [← h] at h2
    exact hx_indep j₁ j₂ hne ⟨hx_inj.ne hne, w i₁ j₁, h1, h2⟩
  let fn : Fin 11 → V := fun a =>
    if h1 : a.val < 3 then t ⟨a.val, h1⟩
    else if h2 : a.val < 5 then x ⟨a.val - 3, by omega⟩
    else w ⟨(a.val - 5) % 3, by omega⟩ ⟨(a.val - 5) / 3, by omega⟩
  have hfn_col : ∀ a : Fin 11, c (fn a) = if a.val < 5 then side else !side := by
    intro a
    by_cases h1 : a.val < 3
    · have h2 : a.val < 5 := by omega
      simp [fn, h1, h2, ht_col]
    · by_cases h2 : a.val < 5
      · simp [fn, h1, h2, hx_col]
      · simp [fn, h1, h2, hw_col]
  have hfn_inj : Function.Injective fn := by
    intro a b hab
    have hcol : (a.val < 5 ↔ b.val < 5) := by
      have h := congrArg c hab
      rw [hfn_col, hfn_col] at h
      by_cases ha : a.val < 5 <;> by_cases hb : b.val < 5 <;> simp [ha, hb] at h ⊢
    by_cases ha5 : a.val < 5
    · have hb5 : b.val < 5 := hcol.mp ha5
      by_cases ha3 : a.val < 3 <;> by_cases hb3 : b.val < 3
      · simp only [fn, ha3, hb3, ↓reduceDIte] at hab
        have h := ht_inj hab
        ext; exact congrArg (Fin.val (n := 3)) h
      · simp only [fn, ha3, hb3, hb5, ↓reduceDIte] at hab
        exact False.elim ((hrel ⟨a.val, ha3⟩ ⟨b.val - 3, by omega⟩).1 hab)
      · simp only [fn, ha3, ha5, hb3, ↓reduceDIte] at hab
        exact False.elim ((hrel ⟨b.val, hb3⟩ ⟨a.val - 3, by omega⟩).1 hab.symm)
      · simp only [fn, ha3, ha5, hb3, hb5, ↓reduceDIte] at hab
        have h := hx_inj hab
        have hv := congrArg Fin.val h
        dsimp at hv
        ext; omega
    · have hb5 : ¬ b.val < 5 := fun hb => ha5 (hcol.mpr hb)
      have ha3 : ¬ a.val < 3 := by omega
      have hb3 : ¬ b.val < 3 := by omega
      simp only [fn, ha3, ha5, hb3, hb5, ↓reduceDIte] at hab
      obtain ⟨h1, h2⟩ := hw_inj _ _ _ _ hab
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp at hv1 hv2
      ext; omega
  have hfn_t : ∀ i : Fin 3, fn ⟨i.val, by omega⟩ = t i := by
    intro i; simp [fn, i.isLt]
  have hfn_x : ∀ j : Fin 2, fn ⟨3 + j.val, by omega⟩ = x j := by
    intro j
    have h1 : ¬ (3 + j.val < 3) := by omega
    have h2 : 3 + j.val < 5 := by omega
    simp [fn, h1, h2]
  have hfn_w : ∀ (i : Fin 3) (j : Fin 2), fn ⟨5 + 3 * j.val + i.val, by omega⟩ = w i j := by
    intro i j
    have h1 : ¬ (5 + 3 * j.val + i.val < 3) := by omega
    have h2 : ¬ (5 + 3 * j.val + i.val < 5) := by omega
    have hmod : (5 + 3 * j.val + i.val - 5) % 3 = i.val := by omega
    have hdiv : (5 + 3 * j.val + i.val - 5) / 3 = j.val := by omega
    simp only [fn, h1, h2, ↓reduceDIte]
    congr 1 <;> ext <;> assumption
  refine ⟨⟨fn, hfn_inj⟩, ?_, hfn_t, hfn_x, hfn_col⟩
  intro a b hab
  change B.Adj (fn a) (fn b)
  rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have ha : fn a = t i := by rw [← hfn_t i]; exact congrArg fn (Fin.ext h1)
    have hb : fn b = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact commonNbr_adj_left B (hrel i j)
  · have ha : fn a = x j := by rw [← hfn_x j]; exact congrArg fn (Fin.ext h1)
    have hb : fn b = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact commonNbr_adj_right B (hrel i j)
  · have hb : fn b = t i := by rw [← hfn_t i]; exact congrArg fn (Fin.ext h1)
    have ha : fn a = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact B.symm.symm _ _ (commonNbr_adj_left B (hrel i j))
  · have hb : fn b = x j := by rw [← hfn_x j]; exact congrArg fn (Fin.ext h1)
    have ha : fn a = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact B.symm.symm _ _ (commonNbr_adj_right B (hrel i j))

omit [Fintype V] [DecidableRel B.Adj] in
/-- Embedding `S3` into `B` from a `rel`-independent triple `t₀, t₁, t₂` and three distinct
common `rel`-neighbors `x₀, x₁, x₂`. -/
lemma embed_S3
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    (hC6 : ¬ ContainsSubgraph B C6)
    {side : Bool}
    {t : Fin 3 → V} {x : Fin 3 → V}
    (ht_col : ∀ i, c (t i) = side)
    (ht_inj : Function.Injective t)
    (ht_indep : ∀ i j, i ≠ j → ¬ rel B (t i) (t j))
    (hx_inj : Function.Injective x)
    (hrel : ∀ (i : Fin 3) (j : Fin 3), rel B (t i) (x j)) :
    ∃ f : Fin 15 ↪ V,
      (∀ a b, S3.Adj a b → B.Adj (f a) (f b)) ∧
      f ⟨3, by decide⟩ = x 0 ∧
      (∀ a : Fin 15, c (f a) = if a.val < 6 then side else !side) := by
  classical
  have hx_col : ∀ j : Fin 3, c (x j) = side := by
    intro j
    have h0 := hrel 0 j
    have h1 := hc _ _ (commonNbr_adj_left B h0)
    have h2 := hc _ _ (commonNbr_adj_right B h0)
    rw [ht_col 0] at h1
    cases hside : side <;> cases hw : c (commonNbr B h0) <;> cases hxj : c (x j) <;> simp_all
  have hx_indep : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ¬ rel B (x j₁) (x j₂) := by
    intro j₁ j₂ hne
    exact Z_rel_indep B c hc hC4 hC6 (ht_inj.ne (by decide : (0 : Fin 3) ≠ 1))
      (ht_indep 0 1 (by decide)) (rel_symm B (hrel 0 j₁)) (rel_symm B (hrel 1 j₁))
      (rel_symm B (hrel 0 j₂)) (rel_symm B (hrel 1 j₂))
  let w : Fin 3 → Fin 3 → V := fun i j => commonNbr B (hrel i j)
  have hw_col : ∀ i j, c (w i j) = !side := by
    intro i j
    have h1 := hc _ _ (commonNbr_adj_left B (hrel i j))
    rw [ht_col i] at h1
    change c (commonNbr B (hrel i j)) = !side
    cases hside : side <;> cases hwc : c (commonNbr B (hrel i j)) <;> simp_all
  have hw_inj : ∀ i₁ j₁ i₂ j₂, w i₁ j₁ = w i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have h1 : B.Adj (t i₁) (w i₁ j₁) := commonNbr_adj_left B (hrel i₁ j₁)
      have h2 : B.Adj (t i₂) (w i₂ j₂) := commonNbr_adj_left B (hrel i₂ j₂)
      rw [← h] at h2
      exact ht_indep i₁ i₂ hne ⟨ht_inj.ne hne, w i₁ j₁, h1, h2⟩
    subst hi
    refine ⟨rfl, ?_⟩
    by_contra hne
    have h1 : B.Adj (x j₁) (w i₁ j₁) := commonNbr_adj_right B (hrel i₁ j₁)
    have h2 : B.Adj (x j₂) (w i₁ j₂) := commonNbr_adj_right B (hrel i₁ j₂)
    rw [← h] at h2
    exact hx_indep j₁ j₂ hne ⟨hx_inj.ne hne, w i₁ j₁, h1, h2⟩
  let fn : Fin 15 → V := fun a =>
    if h1 : a.val < 3 then t ⟨a.val, h1⟩
    else if h2 : a.val < 6 then x ⟨a.val - 3, by omega⟩
    else w ⟨(a.val - 6) % 3, by omega⟩ ⟨(a.val - 6) / 3, by omega⟩
  have hfn_col : ∀ a : Fin 15, c (fn a) = if a.val < 6 then side else !side := by
    intro a
    by_cases h1 : a.val < 3
    · have h2 : a.val < 6 := by omega
      simp [fn, h1, h2, ht_col]
    · by_cases h2 : a.val < 6
      · simp [fn, h1, h2, hx_col]
      · simp [fn, h1, h2, hw_col]
  have hfn_inj : Function.Injective fn := by
    intro a b hab
    have hcol : (a.val < 6 ↔ b.val < 6) := by
      have h := congrArg c hab
      rw [hfn_col, hfn_col] at h
      by_cases ha : a.val < 6 <;> by_cases hb : b.val < 6 <;> simp [ha, hb] at h ⊢
    by_cases ha6 : a.val < 6
    · have hb6 : b.val < 6 := hcol.mp ha6
      by_cases ha3 : a.val < 3 <;> by_cases hb3 : b.val < 3
      · simp only [fn, ha3, hb3, ↓reduceDIte] at hab
        have h := ht_inj hab
        ext; exact congrArg (Fin.val (n := 3)) h
      · simp only [fn, ha3, hb3, hb6, ↓reduceDIte] at hab
        exact False.elim ((hrel ⟨a.val, ha3⟩ ⟨b.val - 3, by omega⟩).1 hab)
      · simp only [fn, ha3, ha6, hb3, ↓reduceDIte] at hab
        exact False.elim ((hrel ⟨b.val, hb3⟩ ⟨a.val - 3, by omega⟩).1 hab.symm)
      · simp only [fn, ha3, ha6, hb3, hb6, ↓reduceDIte] at hab
        have h := hx_inj hab
        have hv := congrArg Fin.val h
        dsimp at hv
        ext; omega
    · have hb6 : ¬ b.val < 6 := fun hb => ha6 (hcol.mpr hb)
      have ha3 : ¬ a.val < 3 := by omega
      have hb3 : ¬ b.val < 3 := by omega
      simp only [fn, ha3, ha6, hb3, hb6, ↓reduceDIte] at hab
      obtain ⟨h1, h2⟩ := hw_inj _ _ _ _ hab
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp at hv1 hv2
      ext; omega
  have hfn_t : ∀ i : Fin 3, fn ⟨i.val, by omega⟩ = t i := by
    intro i; simp [fn, i.isLt]
  have hfn_x : ∀ j : Fin 3, fn ⟨3 + j.val, by omega⟩ = x j := by
    intro j
    have h1 : ¬ (3 + j.val < 3) := by omega
    have h2 : 3 + j.val < 6 := by omega
    simp [fn, h1, h2]
  have hfn_w : ∀ (i : Fin 3) (j : Fin 3), fn ⟨6 + 3 * j.val + i.val, by omega⟩ = w i j := by
    intro i j
    have h1 : ¬ (6 + 3 * j.val + i.val < 3) := by omega
    have h2 : ¬ (6 + 3 * j.val + i.val < 6) := by omega
    have hmod : (6 + 3 * j.val + i.val - 6) % 3 = i.val := by omega
    have hdiv : (6 + 3 * j.val + i.val - 6) / 3 = j.val := by omega
    simp only [fn, h1, h2, ↓reduceDIte]
    congr 1 <;> ext <;> assumption
  refine ⟨⟨fn, hfn_inj⟩, ?_, hfn_x 0, hfn_col⟩
  intro a b hab
  change B.Adj (fn a) (fn b)
  rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have ha : fn a = t i := by rw [← hfn_t i]; exact congrArg fn (Fin.ext h1)
    have hb : fn b = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact commonNbr_adj_left B (hrel i j)
  · have ha : fn a = x j := by rw [← hfn_x j]; exact congrArg fn (Fin.ext h1)
    have hb : fn b = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact commonNbr_adj_right B (hrel i j)
  · have hb : fn b = t i := by rw [← hfn_t i]; exact congrArg fn (Fin.ext h1)
    have ha : fn a = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact B.symm.symm _ _ (commonNbr_adj_left B (hrel i j))
  · have hb : fn b = x j := by rw [← hfn_x j]; exact congrArg fn (Fin.ext h1)
    have ha : fn a = w i j := by rw [← hfn_w i j]; exact congrArg fn (Fin.ext h2)
    rw [ha, hb]; exact B.symm.symm _ _ (commonNbr_adj_right B (hrel i j))

/-- Vertex `u` is a center of a color-aligned `S3` subgraph in `B`. -/
def IsS3Center (u : V) : Prop :=
  ∃ f : Fin 15 ↪ V,
    (∀ a b, S3.Adj a b → B.Adj (f a) (f b)) ∧
    f ⟨3, by decide⟩ = u ∧
    (∀ a : Fin 15, c (f a) = if a.val < 6 then c u else !(c u))

/-- Lemma 3.2: for every `u ∈ S`, `d * (d - 1)^3 ≤ ∑_{v ∈ S, v ≠ u, ¬ rel u v} |Z_uv|`. -/
lemma sum_Z_ge
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hC4 : ¬ ContainsSubgraph B C4)
    (hC6 : ¬ ContainsSubgraph B C6)
    {d : ℕ} (hdeg : ∀ x : V, d ≤ B.degree x)
    (side : Bool) {u : V} (hu : c u = side) :
    let S := (Finset.univ : Finset V).filter (fun x => c x = side)
    let R := S.filter (fun v => v ≠ u ∧ ¬ rel B u v)
    let Z : V → Finset V := fun v => S.filter (fun w => rel B w u ∧ rel B w v)
    d * (d - 1) ^ 3 ≤ ∑ v ∈ R, (Z v).card := by
  classical
  intro S R Z
  -- Count non-backtracking 4-edge walks `(a, w, b, v)` starting from `u`.
  let W4 := (B.neighborFinset u).biUnion fun a =>
    ((B.neighborFinset a).erase u).biUnion fun w =>
      ((B.neighborFinset w).erase a).biUnion fun b =>
        ((B.neighborFinset b).erase w).image fun v => (a, w, b, v)
  have hW4_card : d * (d - 1) ^ 3 ≤ W4.card := by
    have h1 : W4.card = ∑ a ∈ B.neighborFinset u,
        ∑ w ∈ (B.neighborFinset a).erase u,
          ∑ b ∈ (B.neighborFinset w).erase a,
            ((B.neighborFinset b).erase w).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.card_image_of_injective]
            intro v₁ v₂ h; simpa using h
          · intro b₁ _ b₂ _ hb
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            exact hb (by simp at h; exact h.1.symm)
        · intro w₁ _ w₂ _ hw
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, h1⟩
          rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, h2⟩
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact hw (by simp at h; exact h.1.symm)
      · intro a₁ _ a₂ _ ha
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, h1⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, h2⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
        rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩
        exact ha (by simp at h; exact h.1.symm)
    rw [h1]
    have hstep : ∀ x y : V, B.Adj x y → d - 1 ≤ ((B.neighborFinset y).erase x).card := by
      intro x y hxy
      have hmem : x ∈ B.neighborFinset y := (mem_neighborFinset B y x).mpr (B.symm.symm _ _ hxy)
      have h2 := Finset.card_erase_add_one hmem
      have h3 := hdeg y
      rw [← card_neighborFinset_eq_degree] at h3
      omega
    have hdu : d ≤ (B.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree]; exact hdeg u
    calc d * (d - 1) ^ 3
        ≤ (B.neighborFinset u).card * (d - 1) ^ 3 := Nat.mul_le_mul_right _ hdu
      _ = ∑ _a ∈ B.neighborFinset u, (d - 1) * ((d - 1) * (d - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ a ∈ B.neighborFinset u, ∑ w ∈ (B.neighborFinset a).erase u,
            ∑ b ∈ (B.neighborFinset w).erase a, ((B.neighborFinset b).erase w).card := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hua : B.Adj u a := (mem_neighborFinset B u a).mp ha
          calc (d - 1) * ((d - 1) * (d - 1))
              ≤ ((B.neighborFinset a).erase u).card * ((d - 1) * (d - 1)) :=
                Nat.mul_le_mul_right _ (hstep u a hua)
            _ = ∑ _w ∈ (B.neighborFinset a).erase u, (d - 1) * (d - 1) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ w ∈ (B.neighborFinset a).erase u,
                  ∑ b ∈ (B.neighborFinset w).erase a, ((B.neighborFinset b).erase w).card := by
                refine Finset.sum_le_sum fun w hw => ?_
                have haw : B.Adj a w :=
                  (mem_neighborFinset B a w).mp (Finset.mem_of_mem_erase hw)
                calc (d - 1) * (d - 1)
                    ≤ ((B.neighborFinset w).erase a).card * (d - 1) :=
                      Nat.mul_le_mul_right _ (hstep a w haw)
                  _ = ∑ _b ∈ (B.neighborFinset w).erase a, (d - 1) := by
                      rw [Finset.sum_const, smul_eq_mul]
                  _ ≤ ∑ b ∈ (B.neighborFinset w).erase a, ((B.neighborFinset b).erase w).card := by
                      refine Finset.sum_le_sum fun b hb => ?_
                      have hwb : B.Adj w b :=
                        (mem_neighborFinset B w b).mp (Finset.mem_of_mem_erase hb)
                      exact hstep w b hwb
  -- Map `W4` injectively into `Σ v ∈ R, Z v` (represented as `R.biUnion (fun v => (Z v).image (v, ·))`).
  let Target := R.biUnion fun v => (Z v).image fun w => (v, w)
  have hTcard : Target.card = ∑ v ∈ R, (Z v).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective]
      intro w₁ w₂ h; simpa using h
    · intro v₁ _ v₂ _ hv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      exact hv (by simp at h; exact h.1.symm)
  have hsub : W4.image (fun x => (x.2.2.2, x.2.1)) ⊆ Target := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨a, w, b, v⟩, hx, rfl⟩
    simp only [W4, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      mem_neighborFinset] at hx
    rcases hx with ⟨a', ha', w', ⟨hw'u, hw'⟩, b', ⟨hb'a, hb'⟩, v', ⟨hv'w, hv'⟩, hmk⟩
    rcases Prod.mk.inj hmk with ⟨rfl, hmk1⟩
    rcases Prod.mk.inj hmk1 with ⟨rfl, hmk2⟩
    rcases Prod.mk.inj hmk2 with ⟨rfl, rfl⟩
    have hcw : c w' = side := by
      have h1 := hc _ _ ha'; have h2 := hc _ _ hw'; rw [hu] at h1
      cases hside : side <;> cases hca : c a' <;> cases hcw' : c w' <;> simp_all
    have hcv : c v' = side := by
      have h1 := hc _ _ hb'; have h2 := hc _ _ hv'; rw [hcw] at h1
      cases hside : side <;> cases hcb : c b' <;> cases hcv' : c v' <;> simp_all
    have hvu : v' ≠ u := by
      rintro rfl
      exact hb'a (common_nbr_unique B c hc hC4 hw'u (B.symm.symm _ _ hw') ha' hb' (B.symm.symm _ _ hv')).symm
    have hnrel : ¬ rel B u v' := by
      rintro ⟨_, d', hdu, hdv⟩
      have htri := triangle_common_nbr_eq B c hc hC4 hC6 hw'u.symm hv'w.symm hvu
        ha' hw' hb' hv' hdv (B.symm.symm _ _ hdu)
      exact hb'a htri.1.symm
    have hvR : v' ∈ R :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v', hcv⟩, hvu, hnrel⟩
    have hwZ : w' ∈ Z v' :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w', hcw⟩,
        ⟨hw'u, a', B.symm.symm _ _ hw', ha'⟩, ⟨hv'w.symm, b', hb', B.symm.symm _ _ hv'⟩⟩
    exact Finset.mem_biUnion.mpr ⟨v', hvR, Finset.mem_image.mpr ⟨w', hwZ, rfl⟩⟩
  have hinj : Set.InjOn (fun x : V × V × V × V => (x.2.2.2, x.2.1))
      (W4 : Set (V × V × V × V)) := by
    rintro ⟨a₁, w₁, b₁, v₁⟩ h1 ⟨a₂, w₂, b₂, v₂⟩ h2 heq
    rcases Prod.mk.inj heq with ⟨hv, hw⟩
    dsimp only at hv hw
    subst hv; subst hw
    simp only [W4, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase,
      mem_neighborFinset] at h1 h2
    rcases h1 with ⟨a₁', ha1, w₁', ⟨hw1u, hw1⟩, b₁', ⟨hb1a, hb1⟩, v₁', ⟨hv1w, hv1⟩, hmk1⟩
    rcases h2 with ⟨a₂', ha2, w₂', ⟨hw2u, hw2⟩, b₂', ⟨hb2a, hb2⟩, v₂', ⟨hv2w, hv2⟩, hmk2⟩
    rcases Prod.mk.inj hmk1 with ⟨rfl, hmk1'⟩
    rcases Prod.mk.inj hmk1' with ⟨rfl, hmk1''⟩
    rcases Prod.mk.inj hmk1'' with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hmk2 with ⟨rfl, hmk2'⟩
    rcases Prod.mk.inj hmk2' with ⟨rfl, hmk2''⟩
    rcases Prod.mk.inj hmk2'' with ⟨rfl, hv_eq⟩
    subst hv_eq
    have ha_eq : a₁' = a₂' := common_nbr_unique B c hc hC4 hw1u.symm ha1 (B.symm.symm _ _ hw1) ha2 (B.symm.symm _ _ hw2)
    have hb_eq : b₁' = b₂' := common_nbr_unique B c hc hC4 hv1w.symm hb1 (B.symm.symm _ _ hv1) hb2 (B.symm.symm _ _ hv2)
    subst ha_eq; subst hb_eq
    rfl
  calc d * (d - 1) ^ 3 ≤ W4.card := hW4_card
    _ = (W4.image (fun x => (x.2.2.2, x.2.1))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Target.card := Finset.card_le_card hsub
    _ = ∑ v ∈ R, (Z v).card := hTcard

/-- Bound on non-`S3`-center vertices on one bipartition side `side`. -/
lemma side_nonS3_bound
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hfree : ∀ i : FamilyIdx, ¬ ContainsSubgraph B (familyGraph i))
    {d : ℕ} (hdeg : ∀ x : V, d ≤ B.degree x)
    (h4N : 4 * Fintype.card V ≤ d * (d - 1) ^ 3)
    (side : Bool) :
    let U_side := ((Finset.univ : Finset V).filter (fun x => c x = side)).filter
      (fun u => ¬ IsS3Center B c u)
    d * U_side.card * (d * (d - 1) ^ 3) ^ 3 ≤ 16 * (Fintype.card V) ^ 5 := by
  classical
  have hC4 : ¬ ContainsSubgraph B C4 := hfree (Sum.inl ())
  have hC6 : ¬ ContainsSubgraph B C6 := hfree (Sum.inr (Sum.inl ()))
  let N := Fintype.card V
  let S := (Finset.univ : Finset V).filter (fun x => c x = side)
  let U_side := S.filter (fun u => ¬ IsS3Center B c u)
  let L : Finset V → Finset V := fun T => S.filter (fun x => ∀ t ∈ T, rel B x t)
  let T_S := (S.powersetCard 3).filter (fun T =>
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬ rel B a b) ∧ 2 ≤ (L T).card)
  -- Step A: For each `u ∈ U_side`, lower bound `C_u` and bound it by triples in `T_S` containing `u`.
  have hCu_lower : ∀ u ∈ U_side,
      (d * (d - 1) ^ 3) ^ 3 ≤ 48 * N ^ 2 * (T_S.filter (fun T => u ∈ L T)).card := by
    intro u huU
    have huS : u ∈ S := (Finset.mem_filter.mp huU).1
    have hcu : c u = side := (Finset.mem_filter.mp huS).2
    have hnotS3 : ¬ IsS3Center B c u := (Finset.mem_filter.mp huU).2
    let R := S.filter (fun v => v ≠ u ∧ ¬ rel B u v)
    let Z : V → Finset V := fun v => S.filter (fun w => rel B w u ∧ rel B w v)
    have hsumZ : d * (d - 1) ^ 3 ≤ ∑ v ∈ R, (Z v).card :=
      sum_Z_ge B c hc hC4 hC6 hdeg side hcu
    have hRle : R.card ≤ N := Finset.card_le_univ R
    have hsub : ∑ v ∈ R, (Z v).card ≤ (∑ v ∈ R, ((Z v).card - 2)) + 2 * N := by
      calc ∑ v ∈ R, (Z v).card
          ≤ ∑ v ∈ R, (((Z v).card - 2) + 2) := Finset.sum_le_sum fun v _ => by omega
        _ = (∑ v ∈ R, ((Z v).card - 2)) + ∑ _v ∈ R, 2 := Finset.sum_add_distrib
        _ = (∑ v ∈ R, ((Z v).card - 2)) + R.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (∑ v ∈ R, ((Z v).card - 2)) + 2 * N := by omega
    have hhalf : d * (d - 1) ^ 3 ≤ 2 * ∑ v ∈ R, ((Z v).card - 2) := by omega
    have hcube : (d * (d - 1) ^ 3) ^ 3 ≤ 48 * N ^ 2 * ∑ v ∈ R, Nat.choose (Z v).card 3 := by
      have h1 : (d * (d - 1) ^ 3) ^ 3 ≤ (2 * ∑ v ∈ R, ((Z v).card - 2)) ^ 3 :=
        Nat.pow_le_pow_left hhalf 3
      have h2 := sum_cube_le_card_sq_mul_sum_cubes R (fun v => (Z v).card - 2)
      have h3 : ∑ v ∈ R, ((Z v).card - 2) ^ 3 ≤ ∑ v ∈ R, 6 * Nat.choose (Z v).card 3 :=
        Finset.sum_le_sum fun v _ => sub_two_cube_le_six_mul_choose_three (Z v).card
      rw [← Finset.mul_sum] at h3
      have hRsq : R.card ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hRle 2
      calc (d * (d - 1) ^ 3) ^ 3
          ≤ 8 * (∑ v ∈ R, ((Z v).card - 2)) ^ 3 := by
              calc (d * (d - 1) ^ 3) ^ 3 ≤ (2 * ∑ v ∈ R, ((Z v).card - 2)) ^ 3 := h1
                _ = 8 * (∑ v ∈ R, ((Z v).card - 2)) ^ 3 := by ring
        _ ≤ 8 * (R.card ^ 2 * ∑ v ∈ R, ((Z v).card - 2) ^ 3) := Nat.mul_le_mul_left 8 h2
        _ ≤ 8 * (N ^ 2 * (6 * ∑ v ∈ R, Nat.choose (Z v).card 3)) :=
              Nat.mul_le_mul_left 8 (Nat.mul_le_mul hRsq h3)
        _ = 48 * N ^ 2 * ∑ v ∈ R, Nat.choose (Z v).card 3 := by ring
    -- Show `∑ v ∈ R, choose |Z v| 3 ≤ |{T ∈ T_S : u ∈ L T}|` because `|L T| ≤ 2` whenever `u ∈ L T`.
    have hCu_le : ∑ v ∈ R, Nat.choose (Z v).card 3 ≤ (T_S.filter (fun T => u ∈ L T)).card := by
      let Pairs := R.biUnion fun v => ((Z v).powersetCard 3).image fun T => (v, T)
      have hPcard : Pairs.card = ∑ v ∈ R, Nat.choose (Z v).card 3 := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_image_of_injective, Finset.card_powersetCard]
          intro T₁ T₂ h; simpa using h
        · intro v₁ _ v₂ _ hv
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
          exact hv (by simp at h; exact h.1.symm)
      -- Every `(v, T) ∈ Pairs` maps to `T ∈ T_S.filter (u ∈ L ·)`, and `v` is uniquely determined!
      have hsubT : Pairs.image Prod.snd ⊆ T_S.filter (fun T => u ∈ L T) := by
        intro T hT
        rcases Finset.mem_image.mp hT with ⟨⟨v, T'⟩, hp, rfl⟩
        simp only [Pairs, Finset.mem_biUnion, Finset.mem_image] at hp
        rcases hp with ⟨v', hv'R, T'', hT''pow, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        have hv'S : v' ∈ S := (Finset.mem_filter.mp hv'R).1
        have hv'ne : v' ≠ u := (Finset.mem_filter.mp hv'R).2.1
        have hv'nrel : ¬ rel B u v' := (Finset.mem_filter.mp hv'R).2.2
        have hTsub : T'' ⊆ Z v' := (Finset.mem_powersetCard.mp hT''pow).1
        have hTcard : T''.card = 3 := (Finset.mem_powersetCard.mp hT''pow).2
        have hTsubS : T'' ⊆ S := fun t ht => (Finset.mem_filter.mp (hTsub ht)).1
        have huL : u ∈ L T'' := Finset.mem_filter.mpr ⟨huS, fun t ht =>
          rel_symm B (Finset.mem_filter.mp (hTsub ht)).2.1⟩
        have hvL : v' ∈ L T'' := Finset.mem_filter.mpr ⟨hv'S, fun t ht =>
          rel_symm B (Finset.mem_filter.mp (hTsub ht)).2.2⟩
        have hL2 : 2 ≤ (L T'').card := by
          have hsub2 : ({u, v'} : Finset V) ⊆ L T'' := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact huL
            · rw [Finset.mem_singleton.mp hx']; exact hvL
          calc 2 = ({u, v'} : Finset V).card := (Finset.card_pair hv'ne.symm).symm
            _ ≤ (L T'').card := Finset.card_le_card hsub2
        have hTindep : ∀ a ∈ T'', ∀ b ∈ T'', a ≠ b → ¬ rel B a b := by
          intro a ha b hb _
          have ha' := (Finset.mem_filter.mp (hTsub ha)).2
          have hb' := (Finset.mem_filter.mp (hTsub hb)).2
          exact Z_rel_indep B c hc hC4 hC6 hv'ne.symm hv'nrel ha'.1 ha'.2 hb'.1 hb'.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hTsubS, hTcard⟩, hTindep, hL2⟩, huL⟩
      -- Injectivity of `Prod.snd` on `Pairs`: if `(v₁, T)` and `(v₂, T)` are in `Pairs`, then
      -- `u, v₁, v₂ ∈ L T`, so `v₁ = v₂` (otherwise `|L T| ≥ 3` gives an `S3` centered at `u`!).
      have hinjT : Set.InjOn Prod.snd (Pairs : Set (V × Finset V)) := by
        rintro ⟨v₁, T₁⟩ h1 ⟨v₂, T₂⟩ h2 hTeq
        dsimp only at hTeq
        subst hTeq
        suffices hv : v₁ = v₂ by subst hv; rfl
        by_contra hv12
        simp only [Pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image] at h1 h2
        rcases h1 with ⟨v₁', hv1R, T₁', hT1pow, hmk1⟩
        rcases h2 with ⟨v₂', hv2R, T₂', hT2pow, hmk2⟩
        rcases Prod.mk.inj hmk1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj hmk2 with ⟨rfl, hTeq'⟩
        subst hTeq'
        have hv1ne : v₁' ≠ u := (Finset.mem_filter.mp hv1R).2.1
        have hv2ne : v₂' ≠ u := (Finset.mem_filter.mp hv2R).2.1
        have hv1nrel : ¬ rel B u v₁' := (Finset.mem_filter.mp hv1R).2.2
        have hTsub1 : T₂' ⊆ Z v₁' := (Finset.mem_powersetCard.mp hT1pow).1
        have hTsub2 : T₂' ⊆ Z v₂' := (Finset.mem_powersetCard.mp hT2pow).1
        have hTcard : T₂'.card = 3 := (Finset.mem_powersetCard.mp hT1pow).2
        obtain ⟨t₀, t₁, t₂, ht01, ht02, ht12, hTeq3⟩ := Finset.card_eq_three.mp hTcard
        let t : Fin 3 → V := ![t₀, t₁, t₂]
        let x : Fin 3 → V := ![u, v₁', v₂']
        have ht_mem : ∀ i : Fin 3, t i ∈ T₂' := by
          intro i; fin_cases i <;> simp [t, hTeq3]
        have ht_col : ∀ i : Fin 3, c (t i) = side := fun i =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (hTsub1 (ht_mem i))).1).2
        have ht_inj : Function.Injective t := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
          all_goals first | exact ht01 hij | exact ht01 hij.symm | exact ht02 hij
                          | exact ht02 hij.symm | exact ht12 hij | exact ht12 hij.symm
        have ht_indep : ∀ i j : Fin 3, i ≠ j → ¬ rel B (t i) (t j) := by
          intro i j _
          have hi := (Finset.mem_filter.mp (hTsub1 (ht_mem i))).2
          have hj := (Finset.mem_filter.mp (hTsub1 (ht_mem j))).2
          exact Z_rel_indep B c hc hC4 hC6 hv1ne.symm hv1nrel hi.1 hi.2 hj.1 hj.2
        have hx_inj : Function.Injective x := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
          all_goals first | exact hv1ne.symm hij | exact hv1ne hij | exact hv2ne.symm hij
                          | exact hv2ne hij | exact hv12 hij | exact hv12 hij.symm
        have hrel_tx : ∀ (i : Fin 3) (j : Fin 3), rel B (t i) (x j) := by
          intro i j
          fin_cases j
          · exact (Finset.mem_filter.mp (hTsub1 (ht_mem i))).2.1
          · exact (Finset.mem_filter.mp (hTsub1 (ht_mem i))).2.2
          · exact (Finset.mem_filter.mp (hTsub2 (ht_mem i))).2.2
        obtain ⟨f, hf_adj, hf3, hf_col⟩ :=
          embed_S3 B c hc hC4 hC6 ht_col ht_inj ht_indep hx_inj hrel_tx
        exact hnotS3 ⟨f, hf_adj, hf3, by simpa [hcu] using hf_col⟩
      calc ∑ v ∈ R, Nat.choose (Z v).card 3 = Pairs.card := hPcard.symm
        _ = (Pairs.image Prod.snd).card := (Finset.card_image_of_injOn hinjT).symm
        _ ≤ (T_S.filter (fun T => u ∈ L T)).card := Finset.card_le_card hsubT
    calc (d * (d - 1) ^ 3) ^ 3
        ≤ 48 * N ^ 2 * ∑ v ∈ R, Nat.choose (Z v).card 3 := hcube
      _ ≤ 48 * N ^ 2 * (T_S.filter (fun T => u ∈ L T)).card :=
            Nat.mul_le_mul_left _ hCu_le
  -- Step B: Sum over `u ∈ U_side`: each `T ∈ T_S` has at most 2 elements in `U_side ∩ L T`.
  have hsum_U : U_side.card * (d * (d - 1) ^ 3) ^ 3 ≤ 96 * N ^ 2 * T_S.card := by
    have h1 : U_side.card * (d * (d - 1) ^ 3) ^ 3 ≤
        48 * N ^ 2 * ∑ u ∈ U_side, (T_S.filter (fun T => u ∈ L T)).card := by
      rw [Finset.mul_sum]
      calc U_side.card * (d * (d - 1) ^ 3) ^ 3
          = ∑ _u ∈ U_side, (d * (d - 1) ^ 3) ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ U_side, 48 * N ^ 2 * (T_S.filter (fun T => u ∈ L T)).card :=
              Finset.sum_le_sum hCu_lower
    have hswap : ∑ u ∈ U_side, (T_S.filter (fun T => u ∈ L T)).card =
        ∑ T ∈ T_S, (U_side.filter (fun u => u ∈ L T)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hle2 : ∀ T ∈ T_S, (U_side.filter (fun u => u ∈ L T)).card ≤ 2 := by
      intro T hT
      by_contra hgt
      push Not at hgt
      -- Extract 3 distinct elements `x₀, x₁, x₂ ∈ U_side ∩ L T`, giving an `S3` centered at `x₀`!
      obtain ⟨U3, hU3sub, hU3card⟩ :=
        Finset.exists_subset_card_eq (Nat.le_of_lt_succ (by omega : 3 < (U_side.filter (fun u => u ∈ L T)).card + 1))
      obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hU3eq⟩ := Finset.card_eq_three.mp hU3card
      have hTpow := (Finset.mem_filter.mp hT).1
      have hTind := (Finset.mem_filter.mp hT).2.1
      have hTsubS := (Finset.mem_powersetCard.mp hTpow).1
      have hTcard := (Finset.mem_powersetCard.mp hTpow).2
      obtain ⟨t₀, t₁, t₂, ht01, ht02, ht12, hTeq3⟩ := Finset.card_eq_three.mp hTcard
      let t : Fin 3 → V := ![t₀, t₁, t₂]
      let x : Fin 3 → V := ![x₀, x₁, x₂]
      have ht_mem : ∀ i : Fin 3, t i ∈ T := fun i => by fin_cases i <;> simp [t, hTeq3]
      have hx_mem : ∀ j : Fin 3, x j ∈ U_side.filter (fun u => u ∈ L T) := fun j =>
        hU3sub (by fin_cases j <;> simp [x, hU3eq])
      have ht_col : ∀ i : Fin 3, c (t i) = side := fun i =>
        (Finset.mem_filter.mp (hTsubS (ht_mem i))).2
      have ht_inj : Function.Injective t := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
        all_goals first | exact ht01 hij | exact ht01 hij.symm | exact ht02 hij
                        | exact ht02 hij.symm | exact ht12 hij | exact ht12 hij.symm
      have ht_indep : ∀ i j : Fin 3, i ≠ j → ¬ rel B (t i) (t j) := fun i j hne =>
        hTind (t i) (ht_mem i) (t j) (ht_mem j) (ht_inj.ne hne)
      have hx_inj : Function.Injective x := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
        all_goals first | exact hx01 hij | exact hx01 hij.symm | exact hx02 hij
                        | exact hx02 hij.symm | exact hx12 hij | exact hx12 hij.symm
      have hrel_tx : ∀ (i : Fin 3) (j : Fin 3), rel B (t i) (x j) := fun i j =>
        rel_symm B ((Finset.mem_filter.mp (Finset.mem_filter.mp (hx_mem j)).2).2 (t i) (ht_mem i))
      obtain ⟨f, hf_adj, hf3, hf_col⟩ :=
        embed_S3 B c hc hC4 hC6 ht_col ht_inj ht_indep hx_inj hrel_tx
      have hx0U : x 0 ∈ U_side := (Finset.mem_filter.mp (hx_mem 0)).1
      have hcx0 : c (x 0) = side := (Finset.mem_filter.mp (Finset.mem_filter.mp hx0U).1).2
      exact (Finset.mem_filter.mp hx0U).2 ⟨f, hf_adj, hf3, by simpa [hcx0] using hf_col⟩
    have hsum_le : ∑ T ∈ T_S, (U_side.filter (fun u => u ∈ L T)).card ≤ 2 * T_S.card := by
      calc ∑ T ∈ T_S, (U_side.filter (fun u => u ∈ L T)).card
          ≤ ∑ _T ∈ T_S, 2 := Finset.sum_le_sum hle2
        _ = 2 * T_S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc U_side.card * (d * (d - 1) ^ 3) ^ 3
        ≤ 48 * N ^ 2 * ∑ T ∈ T_S, (U_side.filter (fun u => u ∈ L T)).card := by
            rw [← hswap]; exact h1
      _ ≤ 48 * N ^ 2 * (2 * T_S.card) := Nat.mul_le_mul_left _ hsum_le
      _ = 96 * N ^ 2 * T_S.card := by ring
  -- Step C: `J`-freeness implies `6 * d * T_S.card ≤ N^3`.
  have hTS_bound : 6 * d * T_S.card ≤ N ^ 3 := by
    let A : V → V → Finset V := fun y z =>
      S.filter (fun x => x ≠ y ∧ x ≠ z ∧ ¬ rel B x y ∧ ¬ rel B x z ∧ 2 ≤ (L {x, y, z}).card)
    have hA_bound : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ¬ rel B y z → d * (A y z).card ≤ N := by
      intro y hyS z hzS hyz hnrel_yz
      -- First prove `A y z` is `rel`-independent using `J`-freeness!
      have hA_indep : ∀ x₁ ∈ A y z, ∀ x₂ ∈ A y z, ¬ rel B x₁ x₂ := by
        intro x₁ hx1 x₂ hx2 hrel12
        have hx1_f := Finset.mem_filter.mp hx1
        have hx2_f := Finset.mem_filter.mp hx2
        obtain ⟨lam, hlam1, hlam2⟩ := hrel12.2
        have hclam : c lam = !side := by
          have h1 := hc _ _ hlam1
          have hcx1 : c x₁ = side := (Finset.mem_filter.mp hx1_f.1).2
          rw [hcx1] at h1
          cases hside : side <;> cases hcl : c lam <;> simp_all
        -- Build `f₁ : S2 ↪ B` for `{x₁, y, z}` and `f₂ : S2 ↪ B` for `{x₂, y, z}`.
        have build_copy : ∀ x ∈ A y z, ∃ f : Fin 11 ↪ V,
            (∀ a b, S2.Adj a b → B.Adj (f a) (f b)) ∧
            f 0 = x ∧ f 1 = y ∧ f 2 = z ∧
            (∀ a : Fin 11, c (f a) = if a.val < 5 then side else !side) := by
          intro x hx
          have hxf := Finset.mem_filter.mp hx
          obtain ⟨C2, hC2sub, hC2card⟩ := Finset.exists_subset_card_eq hxf.2.2.2.2.2
          obtain ⟨c₀, c₁, hc01, hC2eq⟩ := Finset.card_eq_two.mp hC2card
          let t : Fin 3 → V := ![x, y, z]
          let ctr : Fin 2 → V := ![c₀, c₁]
          have ht_col : ∀ i, c (t i) = side := by
            intro i; fin_cases i
            · exact (Finset.mem_filter.mp hxf.1).2
            · exact (Finset.mem_filter.mp hyS).2
            · exact (Finset.mem_filter.mp hzS).2
          have ht_inj : Function.Injective t := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp [t] at hij ⊢
            all_goals first | exact hxf.2.1 hij | exact hxf.2.1 hij.symm
                            | exact hxf.2.2.1 hij | exact hxf.2.2.1 hij.symm
                            | exact hyz hij | exact hyz hij.symm
          have ht_indep : ∀ i j, i ≠ j → ¬ rel B (t i) (t j) := by
            intro i j hne
            fin_cases i <;> fin_cases j <;> simp [t] at hne ⊢
            · exact hxf.2.2.2.1
            · exact hxf.2.2.2.2.1
            · exact fun h => hxf.2.2.2.1 (rel_symm B h)
            · exact hnrel_yz
            · exact fun h => hxf.2.2.2.2.1 (rel_symm B h)
            · exact fun h => hnrel_yz (rel_symm B h)
          have hctr_inj : Function.Injective ctr := by
            intro i j hij
            fin_cases i <;> fin_cases j <;> simp [ctr] at hij ⊢
            · exact hc01 hij
            · exact hc01 hij.symm
          have hrel_tc : ∀ (i : Fin 3) (j : Fin 2), rel B (t i) (ctr j) := by
            intro i j
            have hcj : ctr j ∈ L {x, y, z} :=
              hC2sub (by fin_cases j <;> simp [ctr, hC2eq])
            have hti : t i ∈ ({x, y, z} : Finset V) := by fin_cases i <;> simp [t]
            exact rel_symm B ((Finset.mem_filter.mp hcj).2 (t i) hti)
          obtain ⟨f, hf_adj, hf_t, _, hf_col⟩ :=
            embed_S2 B c hc hC4 hC6 ht_col ht_inj ht_indep hctr_inj hrel_tc
          exact ⟨f, hf_adj, hf_t 0, hf_t 1, hf_t 2, hf_col⟩
        obtain ⟨f₁, hf1_adj, hf10, hf11, hf12, hf1_col⟩ := build_copy x₁ hx1
        obtain ⟨f₂, hf2_adj, hf20, hf21, hf22, hf2_col⟩ := build_copy x₂ hx2
        let φ : Fin 21 → V := fun u =>
          if h1 : u.val < 11 then f₁ ⟨u.val, h1⟩
          else if h2 : u.val = 11 then f₂ ⟨0, by decide⟩
          else if h3 : u.val < 20 then f₂ ⟨u.val - 9, by omega⟩
          else lam
        have hφ_emb1 : ∀ a : Fin 11, φ (embJ1 a) = f₁ a := by
          intro a; simp [φ, embJ1, a.isLt]
        have hφ_emb2 : ∀ a : Fin 11, φ (embJ2 a) = f₂ a := by
          intro a
          fin_cases a
          · simp [φ, embJ2, embJ2Fn]
          · simp [φ, embJ2, embJ2Fn, hf11, hf21]
          · simp [φ, embJ2, embJ2Fn, hf12, hf22]
          all_goals simp [φ, embJ2, embJ2Fn]
        have hφ_col : ∀ u : Fin 21, c (φ u) = if colorJ0 u then !side else side := by
          intro u
          by_cases h1 : u.val < 11
          · simp only [φ, h1, ↓reduceDIte, hf1_col, colorJ0]
            by_cases h5 : u.val < 5 <;> simp [h5] <;> omega
          · by_cases h2 : u.val = 11
            · simp [φ, h2, hf2_col, colorJ0]
            · by_cases h3 : u.val < 20
              · simp only [φ, h1, h2, h3, ↓reduceDIte, hf2_col, colorJ0]
                have hlt : (u.val - 9 < 5) ↔ ¬ ((5 ≤ u.val ∧ u.val ≤ 10) ∨ 14 ≤ u.val) := by omega
                by_cases h14 : u.val - 9 < 5
                · have hF : ¬ ((5 ≤ u.val ∧ u.val ≤ 10) ∨ 14 ≤ u.val) := hlt.mp h14
                  simp [h14, hF]
                · have hT : (5 ≤ u.val ∧ u.val ≤ 10) ∨ 14 ≤ u.val := by
                    by_contra h; exact h14 (hlt.mpr h)
                  simp [h14, hT]
              · have hu20 : u.val = 20 := by omega
                simp [φ, hclam, colorJ0, hu20]
        have hφ_mono : ∀ u v : Fin 21, φ u = φ v → colorJ0 u = colorJ0 v := by
          intro u v huv
          have h := congrArg c huv
          rw [hφ_col, hφ_col] at h
          cases hcu : colorJ0 u <;> cases hcv : colorJ0 v <;> simp [hcu, hcv] at h ⊢
        have hφ_adj : ∀ u v : Fin 21, J0.Adj u v → B.Adj (φ u) (φ v) := by
          intro u v huv
          rcases huv with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩
          · rw [hφ_emb1, hφ_emb1]; exact hf1_adj a b hab
          · rw [hφ_emb2, hφ_emb2]; exact hf2_adj a b hab
          · have hu' : u = ⟨20, by decide⟩ := Fin.ext hu
            have hv' : v = ⟨0, by decide⟩ := Fin.ext hv
            rw [hu', hv']; simp [φ, hf10]; exact B.symm.symm _ _ hlam1
          · have hu' : u = ⟨20, by decide⟩ := Fin.ext hu
            have hv' : v = ⟨11, by decide⟩ := Fin.ext hv
            rw [hu', hv']; simp [φ, hf20]; exact B.symm.symm _ _ hlam2
          · have hv' : v = ⟨20, by decide⟩ := Fin.ext hv
            have hu' : u = ⟨0, by decide⟩ := Fin.ext hu
            rw [hu', hv']; simp [φ, hf10]; exact hlam1
          · have hv' : v = ⟨20, by decide⟩ := Fin.ext hv
            have hu' : u = ⟨11, by decide⟩ := Fin.ext hu
            rw [hu', hv']; simp [φ, hf20]; exact hlam2
        have hadm : AdmissibleJ (fiberRep φ) := by
          refine ⟨fun u v h => hφ_mono u v ((fiberRep_eq_iff φ u v).mp h), ?_, ?_, ?_⟩
          · intro a b hab
            apply f₁.injective
            rw [← hφ_emb1, ← hφ_emb1]
            exact (fiberRep_eq_iff φ _ _).mp hab
          · intro a b hab
            apply f₂.injective
            rw [← hφ_emb2, ← hφ_emb2]
            exact (fiberRep_eq_iff φ _ _).mp hab
          · intro h011
            have h := (fiberRep_eq_iff φ _ _).mp h011
            simp only [φ] at h
            dsimp at h
            rw [hf10, hf20] at h
            exact hrel12.1 h
        have hcont := contains_quotGraph_of_hom J0_color_proper φ hφ_adj hφ_mono
        exact hfree (Sum.inr (Sum.inr (Sum.inl ⟨fiberRep φ, hadm⟩))) hcont
      -- Disjoint neighborhoods of `A y z` in `V` give `d * |A y z| ≤ N`.
      have hdisj : Set.PairwiseDisjoint (A y z : Set V) (fun x => B.neighborFinset x) := by
        intro x₁ hx1 x₂ hx2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact hA_indep x₁ hx1 x₂ hx2 ⟨hne, w, (mem_neighborFinset B x₁ w).mp hw1,
          (mem_neighborFinset B x₂ w).mp hw2⟩
      calc d * (A y z).card
          = ∑ _x ∈ A y z, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A y z, (B.neighborFinset x).card :=
              Finset.sum_le_sum fun x _ => by rw [card_neighborFinset_eq_degree]; exact hdeg x
        _ = ((A y z).biUnion (fun x => B.neighborFinset x)).card :=
              (Finset.card_biUnion hdisj).symm
        _ ≤ N := Finset.card_le_univ _
    -- Double-count ordered triples `(x, y, z)` with `{x, y, z} ∈ T_S`.
    let Ordered := (S ×ˢ S).biUnion fun p =>
      if p.1 ≠ p.2 ∧ ¬ rel B p.1 p.2 then (A p.1 p.2).image fun x => (x, p.1, p.2) else ∅
    have hOrd_upper : d * Ordered.card ≤ N ^ 3 := by
      have hcard : Ordered.card ≤ ∑ p ∈ S ×ˢ S,
          if p.1 ≠ p.2 ∧ ¬ rel B p.1 p.2 then (A p.1 p.2).card else 0 := by
        calc Ordered.card
            ≤ ∑ p ∈ S ×ˢ S,
                (if p.1 ≠ p.2 ∧ ¬ rel B p.1 p.2
                  then (A p.1 p.2).image fun x => (x, p.1, p.2) else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ p ∈ S ×ˢ S,
                if p.1 ≠ p.2 ∧ ¬ rel B p.1 p.2 then (A p.1 p.2).card else 0 := by
              refine Finset.sum_le_sum fun p _ => ?_
              split_ifs
              · exact Finset.card_image_le
              · simp
      calc d * Ordered.card
          ≤ ∑ p ∈ S ×ˢ S,
              d * (if p.1 ≠ p.2 ∧ ¬ rel B p.1 p.2 then (A p.1 p.2).card else 0) := by
            rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left d hcard
        _ ≤ ∑ _p ∈ S ×ˢ S, N := by
            refine Finset.sum_le_sum fun p hp => ?_
            split_ifs with h
            · exact hA_bound p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2 h.1 h.2
            · simp
        _ = (S ×ˢ S).card * N := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (N * N) * N := by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_right N (Nat.mul_le_mul (Finset.card_le_univ S) (Finset.card_le_univ S))
        _ = N ^ 3 := by ring
    -- Each `T ∈ T_S` gives 6 distinct triples in `Ordered`.
    have hOrd_lower : 6 * T_S.card ≤ Ordered.card := by
      -- Map each `T ∈ T_S` to the 6 permutations of its 3 elements.
      let Perms : Finset V → Finset (V × V × V) := fun T =>
        ((T ×ˢ T) ×ˢ T).filter (fun q => q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2) |>.image
          (fun q => (q.1.1, q.1.2, q.2))
      have hPerms_card : ∀ T ∈ T_S, (Perms T).card = 6 := fun T hT =>
        card_perms_of_card_three (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
      have hPerms_disj : Set.PairwiseDisjoint (T_S : Set (Finset V)) Perms := by
        intro T₁ hT1 T₂ hT2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨x, y, z⟩ h1 h2
        simp only [Perms, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
        rcases h1 with ⟨⟨⟨x₁, y₁⟩, z₁⟩, ⟨⟨⟨hx1, hy1⟩, hz1⟩, hxy1, hxz1, hyz1⟩, hmk1⟩
        rcases h2 with ⟨⟨⟨x₂, y₂⟩, z₂⟩, ⟨⟨⟨hx2, hy2⟩, hz2⟩, _⟩, hmk2⟩
        dsimp only at *
        simp only [Prod.mk.injEq] at hmk1 hmk2
        rcases hmk1 with ⟨h1a, h1c, h1d⟩
        rcases hmk2 with ⟨h2a, h2c, h2d⟩
        rw [h1a] at hx1 hxy1 hxz1; rw [h1c] at hy1 hxy1 hyz1; rw [h1d] at hz1 hxz1 hyz1
        rw [h2a] at hx2; rw [h2c] at hy2; rw [h2d] at hz2
        have hsub1 : ({x, y, z} : Finset V) ⊆ T₁ := by
          intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        have hsub2 : ({x, y, z} : Finset V) ⊆ T₂ := by
          intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        have hc3 : ({x, y, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hyz1]
          · simp [hxy1, hxz1]
        have h1eq : ({x, y, z} : Finset V) = T₁ := Finset.eq_of_subset_of_card_le hsub1
          (by rw [hc3, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT1).1).2])
        have h2eq : ({x, y, z} : Finset V) = T₂ := Finset.eq_of_subset_of_card_le hsub2
          (by rw [hc3, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT2).1).2])
        exact hne (h1eq.symm.trans h2eq)
      have hPerms_sub : T_S.biUnion Perms ⊆ Ordered := by
        intro ⟨x, y, z⟩ h
        rcases Finset.mem_biUnion.mp h with ⟨T, hT, hp⟩
        simp only [Perms, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨x', y'⟩, z'⟩, ⟨⟨⟨hx, hy⟩, hz⟩, hxy, hxz, hyz⟩, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, hmk'⟩; rcases Prod.mk.inj hmk' with ⟨rfl, rfl⟩
        have hTsubS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
        have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
        have hTind := (Finset.mem_filter.mp hT).2.1
        have hTL2 := (Finset.mem_filter.mp hT).2.2
        have hTeq : ({x', y', z'} : Finset V) = T := by
          apply Finset.eq_of_subset_of_card_le
          · intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
          · rw [hTcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hyz]
            · simp [hxy, hxz]
        have hyz_cond : y' ≠ z' ∧ ¬ rel B y' z' := ⟨hyz, hTind y' hy z' hz hyz⟩
        have hxA : x' ∈ A y' z' := Finset.mem_filter.mpr
          ⟨hTsubS hx, hxy, hxz, hTind x' hx y' hy hxy, hTind x' hx z' hz hxz, hTeq ▸ hTL2⟩
        refine Finset.mem_biUnion.mpr ⟨(y', z'), Finset.mem_product.mpr ⟨hTsubS hy, hTsubS hz⟩, ?_⟩
        rw [if_pos hyz_cond]
        exact Finset.mem_image.mpr ⟨x', hxA, rfl⟩
      calc 6 * T_S.card = ∑ T ∈ T_S, (Perms T).card := by
            rw [Finset.sum_congr rfl hPerms_card, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = (T_S.biUnion Perms).card := (Finset.card_biUnion hPerms_disj).symm
        _ ≤ Ordered.card := Finset.card_le_card hPerms_sub
    calc 6 * d * T_S.card = d * (6 * T_S.card) := by ring
      _ ≤ d * Ordered.card := Nat.mul_le_mul_left d hOrd_lower
      _ ≤ N ^ 3 := hOrd_upper
  -- Combine Steps B and C:
  have hcomb_exact : 6 * (d * U_side.card * (d * (d - 1) ^ 3) ^ 3) ≤ 6 * (16 * N ^ 5) := by
    calc 6 * (d * U_side.card * (d * (d - 1) ^ 3) ^ 3)
        = (6 * d) * (U_side.card * (d * (d - 1) ^ 3) ^ 3) := by ring
      _ ≤ (6 * d) * (96 * N ^ 2 * T_S.card) := Nat.mul_le_mul_left _ hsum_U
      _ = 96 * N ^ 2 * (6 * d * T_S.card) := by ring
      _ ≤ 96 * N ^ 2 * N ^ 3 := Nat.mul_le_mul_left _ hTS_bound
      _ = 6 * (16 * N ^ 5) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb_exact (by decide : 0 < 6)

omit [Fintype V] [DecidableRel B.Adj] in
/-- `K`-freeness: every edge of `B` has at least one endpoint that is NOT an `S3`-center. -/
lemma edge_has_nonS3_endpoint
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hfree : ∀ i : FamilyIdx, ¬ ContainsSubgraph B (familyGraph i))
    {u v : V} (huv : B.Adj u v) :
    ¬ IsS3Center B c u ∨ ¬ IsS3Center B c v := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨⟨f₁, hf1_adj, hf13, hf1_col⟩, ⟨f₂, hf2_adj, hf23, hf2_col⟩⟩
  have hcuv : c v = !(c u) := by
    have h1 := hc u v huv
    cases hcu : c u <;> cases hcv : c v <;> simp_all
  let φ : Fin 30 → V := fun x =>
    if hx : x.val < 15 then f₁ ⟨x.val, hx⟩ else f₂ ⟨x.val - 15, by omega⟩
  have hφ1 : ∀ a : Fin 15, φ (embK1 a) = f₁ a := by
    intro a; simp [φ, embK1, a.isLt]
  have hφ2 : ∀ a : Fin 15, φ (embK2 a) = f₂ a := by
    intro a
    have hnot : ¬ (a.val + 15 < 15) := by omega
    simp [φ, embK2, hnot]
  have hφ_col : ∀ x : Fin 30, c (φ x) = if colorK0 x then !(c u) else c u := by
    intro x
    by_cases hx : x.val < 15
    · simp only [φ, hx, ↓reduceDIte, hf1_col, colorK0]
      by_cases h6 : x.val < 6
      · have hF : ¬ ((6 ≤ x.val ∧ x.val ≤ 14) ∨ (15 ≤ x.val ∧ x.val ≤ 20)) := by omega
        simp [h6, hF]
      · have hT : (6 ≤ x.val ∧ x.val ≤ 14) ∨ (15 ≤ x.val ∧ x.val ≤ 20) := by omega
        simp [h6, hT]
    · simp only [φ, hx, ↓reduceDIte, hf2_col, hcuv, colorK0]
      by_cases h6 : x.val - 15 < 6
      · have hT : (6 ≤ x.val ∧ x.val ≤ 14) ∨ (15 ≤ x.val ∧ x.val ≤ 20) := by omega
        simp [h6, hT]
      · have hF : ¬ ((6 ≤ x.val ∧ x.val ≤ 14) ∨ (15 ≤ x.val ∧ x.val ≤ 20)) := by omega
        simp [h6, hF, Bool.not_not]
  have hφ_mono : ∀ x y : Fin 30, φ x = φ y → colorK0 x = colorK0 y := by
    intro x y hxy
    have h := congrArg c hxy
    rw [hφ_col, hφ_col] at h
    cases hcx : colorK0 x <;> cases hcy : colorK0 y <;> simp [hcx, hcy] at h ⊢
  have hφ_adj : ∀ x y : Fin 30, K0.Adj x y → B.Adj (φ x) (φ y) := by
    intro x y hxy
    rcases hxy with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hφ1, hφ1]; exact hf1_adj a b hab
    · rw [hφ2, hφ2]; exact hf2_adj a b hab
    · have hx' : x = ⟨3, by decide⟩ := Fin.ext hx
      have hy' : y = ⟨18, by decide⟩ := Fin.ext hy
      rw [hx', hy']; simp only [φ]; dsimp
      change B.Adj (f₁ ⟨3, by decide⟩) (f₂ ⟨3, by decide⟩)
      rw [hf13, hf23]; exact huv
    · have hx' : x = ⟨18, by decide⟩ := Fin.ext hx
      have hy' : y = ⟨3, by decide⟩ := Fin.ext hy
      rw [hx', hy']; simp only [φ]; dsimp
      change B.Adj (f₂ ⟨3, by decide⟩) (f₁ ⟨3, by decide⟩)
      rw [hf13, hf23]; exact B.symm.symm _ _ huv
  have hadm : AdmissibleK (fiberRep φ) := by
    refine ⟨fun x y h => hφ_mono x y ((fiberRep_eq_iff φ x y).mp h), ?_, ?_⟩
    · intro a b hab
      apply f₁.injective
      rw [← hφ1, ← hφ1]
      exact (fiberRep_eq_iff φ _ _).mp hab
    · intro a b hab
      apply f₂.injective
      rw [← hφ2, ← hφ2]
      exact (fiberRep_eq_iff φ _ _).mp hab
  have hcont := contains_quotGraph_of_hom K0_color_proper φ hφ_adj hφ_mono
  exact hfree (Sum.inr (Sum.inr (Sum.inr ⟨fiberRep φ, hadm⟩))) hcont

/-- Core bound on a nonempty `F`-free bipartite graph `B` with minimum degree `≥ d ≥ 17`:
`d^16 ≤ 131072 * |V|^5`. -/
lemma bipartite_min_degree_bound
    (hc : ∀ u v, B.Adj u v → c u ≠ c v)
    (hfree : ∀ i : FamilyIdx, ¬ ContainsSubgraph B (familyGraph i))
    {d : ℕ} (hd17 : 17 ≤ d) (hne : Nonempty V)
    (hdeg : ∀ x : V, d ≤ B.degree x) :
    d ^ 16 ≤ 131072 * (Fintype.card V) ^ 5 := by
  classical
  let N := Fintype.card V
  have hNpos : 1 ≤ N := Fintype.card_pos_iff.mpr hne
  by_cases h4N : 4 * N ≤ d * (d - 1) ^ 3
  · have hC4 : ¬ ContainsSubgraph B C4 := hfree (Sum.inl ())
    have hC6 : ¬ ContainsSubgraph B C6 := hfree (Sum.inr (Sum.inl ()))
    let U := (Finset.univ : Finset V).filter (fun u => ¬ IsS3Center B c u)
    let Uf := ((Finset.univ : Finset V).filter (fun x => c x = false)).filter
      (fun u => ¬ IsS3Center B c u)
    let Ut := ((Finset.univ : Finset V).filter (fun x => c x = true)).filter
      (fun u => ¬ IsS3Center B c u)
    have hUcard : U.card = Uf.card + Ut.card := by
      have hunion : U = Uf ∪ Ut := by
        ext u; simp only [U, Uf, Ut, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases c u <;> simp
      have hdisj : Disjoint Uf Ut := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu2).1).2
        rw [h1] at h2; exact Bool.false_ne_true h2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hUf := side_nonS3_bound B c hc hfree hdeg h4N false
    have hUt := side_nonS3_bound B c hc hfree hdeg h4N true
    have hU_bound : d * U.card * (d * (d - 1) ^ 3) ^ 3 ≤ 32 * N ^ 5 := by
      change d * Uf.card * (d * (d - 1) ^ 3) ^ 3 ≤ 16 * N ^ 5 at hUf
      change d * Ut.card * (d * (d - 1) ^ 3) ^ 3 ≤ 16 * N ^ 5 at hUt
      rw [hUcard]
      linarith
    -- `U` is a vertex cover of `B`, so `e(B) ≤ ∑ u ∈ U, B.degree u`.
    have hcover : B.edgeFinset.card ≤ ∑ u ∈ U, B.degree u := by
      have hsub : B.edgeFinset ⊆ U.biUnion (fun u => (B.neighborFinset u).image (fun v => s(u, v))) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : B.Adj u v := (mem_edgeFinset (G := B)).mp he
          rcases edge_has_nonS3_endpoint B c hc hfree huv with hu | hv
          · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩,
              Finset.mem_image.mpr ⟨v, (mem_neighborFinset B u v).mpr huv, rfl⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩,
              Finset.mem_image.mpr ⟨u, (mem_neighborFinset B v u).mpr (B.symm.symm _ _ huv), Sym2.eq_swap⟩⟩
      calc B.edgeFinset.card
          ≤ (U.biUnion (fun u => (B.neighborFinset u).image (fun v => s(u, v)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ u ∈ U, ((B.neighborFinset u).image (fun v => s(u, v))).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ U, (B.neighborFinset u).card := Finset.sum_le_sum fun u _ => Finset.card_image_le
        _ = ∑ u ∈ U, B.degree u := by simp_rw [card_neighborFinset_eq_degree]
    -- `N * d ≤ 2 * e(B) ≤ 2 * ∑ u ∈ U, deg(u)` and `deg(u) * (d - 1)^2 ≤ N`.
    have hNd : N * d ≤ 2 * ∑ u ∈ U, B.degree u := by
      have h1 : N * d ≤ ∑ v : V, B.degree v := by
        calc N * d = ∑ _v : V, d := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ ∑ v : V, B.degree v := Finset.sum_le_sum fun v _ => hdeg v
      rw [sum_degrees_eq_twice_card_edges] at h1
      omega
    have hU_lower : d * (d - 1) ^ 2 ≤ 2 * U.card := by
      have hmul : N * (d * (d - 1) ^ 2) ≤ N * (2 * U.card) := by
        calc N * (d * (d - 1) ^ 2)
            = (N * d) * (d - 1) ^ 2 := by ring
          _ ≤ (2 * ∑ u ∈ U, B.degree u) * (d - 1) ^ 2 := Nat.mul_le_mul_right _ hNd
          _ = 2 * ∑ u ∈ U, (B.degree u * (d - 1) ^ 2) := by rw [mul_assoc, Finset.sum_mul]
          _ ≤ 2 * ∑ _u ∈ U, N := Nat.mul_le_mul_left 2
                (Finset.sum_le_sum fun u _ => degree_mul_sq_le_card B c hc hC4 hC6 hdeg u)
          _ = N * (2 * U.card) := by rw [Finset.sum_const, smul_eq_mul]; ring
      exact Nat.le_of_mul_le_mul_left hmul hNpos
    have hpow : d ^ 5 * (d - 1) ^ 11 ≤ 64 * N ^ 5 := by
      calc d ^ 5 * (d - 1) ^ 11
          = (d * (d - 1) ^ 2) * (d * (d * (d - 1) ^ 3) ^ 3) := by ring
        _ ≤ (2 * U.card) * (d * (d * (d - 1) ^ 3) ^ 3) := Nat.mul_le_mul_right _ hU_lower
        _ = 2 * (d * U.card * (d * (d - 1) ^ 3) ^ 3) := by ring
        _ ≤ 2 * (32 * N ^ 5) := Nat.mul_le_mul_left 2 hU_bound
        _ = 64 * N ^ 5 := by ring
    have hd_le : d ≤ 2 * (d - 1) := by omega
    have hd11 : d ^ 11 ≤ 2048 * (d - 1) ^ 11 := by
      calc d ^ 11 ≤ (2 * (d - 1)) ^ 11 := Nat.pow_le_pow_left hd_le 11
        _ = 2048 * (d - 1) ^ 11 := by ring
    calc d ^ 16 = d ^ 5 * d ^ 11 := by ring
      _ ≤ d ^ 5 * (2048 * (d - 1) ^ 11) := Nat.mul_le_mul_left _ hd11
      _ = 2048 * (d ^ 5 * (d - 1) ^ 11) := by ring
      _ ≤ 2048 * (64 * N ^ 5) := Nat.mul_le_mul_left 2048 hpow
      _ = 131072 * N ^ 5 := by ring
  · -- Easy case: `d * (d - 1)^3 < 4 * N` already forces `d^16 ≤ 131072 * N^5`!
    push Not at h4N
    have hd_le : d ≤ 2 * (d - 1) := by omega
    have hd4 : d ^ 4 ≤ 32 * N := by
      have h3 : d ^ 3 ≤ 8 * (d - 1) ^ 3 := by
        calc d ^ 3 ≤ (2 * (d - 1)) ^ 3 := Nat.pow_le_pow_left hd_le 3
          _ = 8 * (d - 1) ^ 3 := by ring
      calc d ^ 4 = d * d ^ 3 := by ring
        _ ≤ d * (8 * (d - 1) ^ 3) := Nat.mul_le_mul_left d h3
        _ = 8 * (d * (d - 1) ^ 3) := by ring
        _ ≤ 8 * (4 * N) := Nat.mul_le_mul_left 8 (Nat.le_of_lt h4N)
        _ = 32 * N := by ring
    have hN45 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right hNpos (by decide)
    -- Wait: `32^4 = 1048576 > 131072`! Let's use the sharper `16 * d ≤ 17 * (d - 1)` since `d ≥ 17`!
    have hd16_17 : 16 * d ≤ 17 * (d - 1) := by omega
    have h4096 : 4096 * d ^ 4 ≤ 19652 * N := by
      have h3 : 4096 * d ^ 3 ≤ 4913 * (d - 1) ^ 3 := by
        calc 4096 * d ^ 3 = (16 * d) ^ 3 := by ring
          _ ≤ (17 * (d - 1)) ^ 3 := Nat.pow_le_pow_left hd16_17 3
          _ = 4913 * (d - 1) ^ 3 := by ring
      calc 4096 * d ^ 4 = d * (4096 * d ^ 3) := by ring
        _ ≤ d * (4913 * (d - 1) ^ 3) := Nat.mul_le_mul_left d h3
        _ = 4913 * (d * (d - 1) ^ 3) := by ring
        _ ≤ 4913 * (4 * N) := Nat.mul_le_mul_left 4913 (Nat.le_of_lt h4N)
        _ = 19652 * N := by ring
    have hd4' : d ^ 4 ≤ 5 * N := by omega
    calc d ^ 16 = (d ^ 4) ^ 4 := by ring
      _ ≤ (5 * N) ^ 4 := Nat.pow_le_pow_left hd4' 4
      _ = 625 * N ^ 4 := by ring
      _ ≤ 131072 * N ^ 5 := Nat.mul_le_mul (by decide) hN45

end CoreAnalysis

/-- Proposition 3.4 (integer form): every `F`-free graph `G` on `Fin n` satisfies
`e(G)^16 ≤ 64^16 * n^21`. -/
theorem edge_bound_pow16 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : ∀ i : FamilyIdx, ¬ ContainsSubgraph G (familyGraph i)) :
    G.edgeFinset.card ^ 16 ≤ 64 ^ 16 * n ^ 21 := by
  classical
  let m := G.edgeFinset.card
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : m = 0 := by
      have hsq := edgeSet_ncard_le_sq G
      rw [← coe_edgeFinset G, Set.ncard_coe_finset] at hsq
      change m ≤ 0 * 0 at hsq
      omega
    change m ^ 16 ≤ 64 ^ 16 * 0 ^ 21
    rw [hm0]; simp
  have hn1 : 1 ≤ n := by omega
  by_cases hm : m < 64 * n
  · have hpow : n ^ 16 ≤ n ^ 21 := Nat.pow_le_pow_right hn1 (by decide)
    calc m ^ 16 ≤ (64 * n) ^ 16 := Nat.pow_le_pow_left (Nat.le_of_lt hm) 16
      _ = 64 ^ 16 * n ^ 16 := by ring
      _ ≤ 64 ^ 16 * n ^ 21 := Nat.mul_le_mul_left _ hpow
  · push Not at hm
    obtain ⟨c, hcut⟩ := exists_bipartite_subgraph_half_edges G
    let G1 := cutGraph G c
    let t := m / (4 * n)
    have ht16 : 16 ≤ t := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * n)]
      omega
    have hmt : m ≤ 5 * n * (t + 1) := by
      have hrem := Nat.lt_div_mul_add (a := m) (b := 4 * n) (by omega)
      have hteq : t = m / (4 * n) := rfl
      nlinarith
    have hgt : t * Fintype.card (Fin n) < G1.edgeFinset.card := by
      rw [Fintype.card_fin]
      have h4nt : 4 * n * t ≤ m := by
        have h1 := Nat.div_mul_le_self m (4 * n)
        have hteq : t = m / (4 * n) := rfl
        nlinarith
      have hmG1 : m ≤ 2 * G1.edgeFinset.card := hcut
      nlinarith
    obtain ⟨A, hAne, hAdeg⟩ := exists_induced_min_degree G1 t hgt
    let B := G1.induce (A : Set (Fin n))
    let cB : A → Bool := fun x => c x.1
    have hcB : ∀ u v : A, B.Adj u v → cB u ≠ cB v := fun _ _ h => h.2
    have hBfree : ∀ i : FamilyIdx, ¬ ContainsSubgraph B (familyGraph i) := by
      intro i ⟨f, hf⟩
      refine hfree i ⟨⟨fun w => (f w).1, fun a b h => f.injective (Subtype.ext h)⟩, ?_⟩
      intro u v huv
      exact (hf u v huv).1
    have hneA : Nonempty A := let ⟨x, hx⟩ := hAne; ⟨⟨x, hx⟩⟩
    have hd_bound : (t + 1) ^ 16 ≤ 131072 * (Fintype.card A) ^ 5 :=
      bipartite_min_degree_bound B cB hcB hBfree (by omega) hneA hAdeg
    have hA_le : Fintype.card A ≤ n := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ A |>.trans (by simp)
    have hd_bound' : (t + 1) ^ 16 ≤ 131072 * n ^ 5 :=
      hd_bound.trans (Nat.mul_le_mul_left 131072 (Nat.pow_le_pow_left hA_le 5))
    have hconst : 5 ^ 16 * 131072 ≤ 64 ^ 16 := by norm_num
    calc m ^ 16 ≤ (5 * n * (t + 1)) ^ 16 := Nat.pow_le_pow_left hmt 16
      _ = 5 ^ 16 * n ^ 16 * (t + 1) ^ 16 := by ring
      _ ≤ 5 ^ 16 * n ^ 16 * (131072 * n ^ 5) := Nat.mul_le_mul_left _ hd_bound'
      _ = (5 ^ 16 * 131072) * n ^ 21 := by ring
      _ ≤ 64 ^ 16 * n ^ 21 := Nat.mul_le_mul_right _ hconst

/-- Proposition 3.4 (real-exponent form): for every `n : ℕ` and every `F`-free graph `G` on
`Fin n`, `G.edgeSet.ncard ≤ 64 * n^(21/16)`. -/
theorem edge_bound_rpow {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : ∀ i : FamilyIdx, ¬ ContainsSubgraph G (familyGraph i)) :
    (G.edgeSet.ncard : ℝ) ≤ 64 * (n : ℝ) ^ ((21 : ℝ) / 16) := by
  classical
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset G, Set.ncard_coe_finset]
  rw [hncard]
  have hnat : (G.edgeFinset.card : ℝ) ^ (16 : ℕ) ≤ (64 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ (21 : ℕ) := by
    exact_mod_cast edge_bound_pow16 G hfree
  have hpos_lhs : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  have hpos_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hpos_rhs : (0 : ℝ) ≤ 64 * (n : ℝ) ^ ((21 : ℝ) / 16) := by positivity
  have hrhs_pow : (64 * (n : ℝ) ^ ((21 : ℝ) / 16)) ^ (16 : ℕ) =
      (64 : ℝ) ^ (16 : ℕ) * (n : ℝ) ^ (21 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((21 : ℝ) / 16)) 16,
        ← Real.rpow_mul hpos_n]
    norm_num
  rw [← hrhs_pow] at hnat
  exact le_of_pow_le_pow_left₀ (by norm_num : (16 : ℕ) ≠ 0) hpos_rhs hnat

end Erdos575
