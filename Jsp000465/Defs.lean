import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
# Core Definitions and Forbidden Family for Erdős Problem #575 (`JSP-000465`)

Clean-room Lean 4 formalization of the finite forbidden family
`F = {C_4, C_6} ∪ J ∪ K` of connected bipartite graphs (each containing a cycle)
disproving the Erdős–Simonovits compactness conjecture (Erdős Problem #575 / `JSP-000465`).

Mathematical attribution:
- Conjecture: P. Erdős and M. Simonovits (1982).
- Connected bipartite counterexample: internal OpenAI model (2026),
  `ten-proofs-oai.pdf`, Theorem 1.1.
- Clean-room Lean 4.31.0 formalization (with self-contained `2 × 2` coordinate proofs
  for the symplectic generalized quadrangle `W(q)`): Lluis Eriksson.
-/

namespace Erdos575

open SimpleGraph Finset

/-- `G` contains a subgraph isomorphic to `H` iff there is an injective graph homomorphism
`H → G`. -/
def ContainsSubgraph {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : W ↪ V, ∀ u v, H.Adj u v → G.Adj (f u) (f v)

/-- A graph is bipartite iff it admits a proper 2-coloring into `Bool`. -/
def IsBipartite {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v, H.Adj u v → c u ≠ c v

/-- A graph contains a cycle iff there is a vertex `v` and a cycle walk from `v` to `v`. -/
def HasCycle {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : H.Walk v v), p.IsCycle

/-- Extremal number `ex(n, F)` for a finite indexed family of finite graphs. -/
noncomputable def exFamily (n m : ℕ) (k : Fin m → ℕ)
    (H : ∀ i : Fin m, SimpleGraph (Fin (k i))) : ℕ :=
  sSup {e : ℕ | ∃ (G : SimpleGraph (Fin n)),
    (∀ i : Fin m, ¬ ContainsSubgraph G (H i)) ∧ G.edgeSet.ncard = e}

/-- Extremal number `ex(n, H)` for a single finite graph `H`. -/
noncomputable def exGraph (n : ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) : ℕ :=
  sSup {e : ℕ | ∃ (G : SimpleGraph (Fin n)),
    ¬ ContainsSubgraph G H ∧ G.edgeSet.ncard = e}

lemma edgeSet_ncard_le_sq {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard ≤ n * n := by
  classical
  have hfin : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← coe_edgeFinset G, Set.ncard_coe_finset]
  rw [hfin]
  have h1 : G.edgeFinset.card ≤ Fintype.card (Sym2 (Fin n)) := Finset.card_le_univ _
  have h2 : Fintype.card (Sym2 (Fin n)) = (n + 1) * n / 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right]
    simp
  have h3 : (n + 1) * n / 2 ≤ n * n := by
    apply Nat.div_le_of_le_mul
    nlinarith
  omega

lemma bddAbove_exFamily_set (n m : ℕ) (k : Fin m → ℕ)
    (H : ∀ i : Fin m, SimpleGraph (Fin (k i))) :
    BddAbove {e : ℕ | ∃ (G : SimpleGraph (Fin n)),
      (∀ i : Fin m, ¬ ContainsSubgraph G (H i)) ∧ G.edgeSet.ncard = e} := by
  refine ⟨n * n, ?_⟩
  rintro e ⟨G, _, rfl⟩
  exact edgeSet_ncard_le_sq G

lemma bddAbove_exGraph_set (n : ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) :
    BddAbove {e : ℕ | ∃ (G : SimpleGraph (Fin n)),
      ¬ ContainsSubgraph G H ∧ G.edgeSet.ncard = e} := by
  refine ⟨n * n, ?_⟩
  rintro e ⟨G, _, rfl⟩
  exact edgeSet_ncard_le_sq G

lemma le_exGraph {n k : ℕ} {H : SimpleGraph (Fin k)} (G : SimpleGraph (Fin n))
    (hfree : ¬ ContainsSubgraph G H) :
    G.edgeSet.ncard ≤ exGraph n H :=
  le_csSup (bddAbove_exGraph_set n H) ⟨G, hfree, rfl⟩

lemma exFamily_le {n m : ℕ} {k : Fin m → ℕ}
    {H : ∀ i : Fin m, SimpleGraph (Fin (k i))} {B : ℕ}
    (hB : ∀ G : SimpleGraph (Fin n), (∀ i, ¬ ContainsSubgraph G (H i)) → G.edgeSet.ncard ≤ B) :
    exFamily n m k H ≤ B := by
  by_cases hne : ({e : ℕ | ∃ (G : SimpleGraph (Fin n)),
      (∀ i : Fin m, ¬ ContainsSubgraph G (H i)) ∧ G.edgeSet.ncard = e}).Nonempty
  · exact csSup_le hne (by rintro e ⟨G, hfree, rfl⟩; exact hB G hfree)
  · rw [exFamily, Set.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma containsSubgraph_trans {U V W : Type*} {G : SimpleGraph U}
    {H : SimpleGraph V} {K : SimpleGraph W}
    (hGH : ContainsSubgraph G H) (hHK : ContainsSubgraph H K) :
    ContainsSubgraph G K := by
  rcases hGH with ⟨f, hf⟩
  rcases hHK with ⟨g, hg⟩
  exact ⟨g.trans f, fun u v huv => hf _ _ (hg u v huv)⟩

/-- Padding a graph with isolated vertices preserves `H`-freeness whenever `H` is connected
and has at least one edge. -/
lemma pad_preserves_free {n N k : ℕ} (hnN : n ≤ N)
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin k)}
    (hHconn : H.Connected) (hHedge : ∃ u v, H.Adj u v)
    (hfree : ¬ ContainsSubgraph G H) :
    ∃ G' : SimpleGraph (Fin N),
      ¬ ContainsSubgraph G' H ∧ G'.edgeSet.ncard = G.edgeSet.ncard := by
  classical
  let emb : Fin n ↪ Fin N := Fin.castLEEmb hnN
  let G' : SimpleGraph (Fin N) :=
    { Adj := fun a b => ∃ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
      symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, G.symm.symm _ _ h⟩⟩
      loopless := ⟨fun _ ⟨ha, _, h⟩ => G.loopless.irrefl ⟨_, ha⟩ h⟩ }
  refine ⟨G', ?_, ?_⟩
  · rintro ⟨f, hf⟩
    rcases hHedge with ⟨u₀, v₀, huv₀⟩
    have hmem : ∀ w : Fin k, (f w).val < n := by
      intro w
      rcases hHconn w u₀ with ⟨p⟩
      cases p with
      | nil => exact (hf u₀ v₀ huv₀).1
      | @cons _ b _ hab _ => exact (hf _ _ hab).1
    refine hfree ⟨⟨fun w => ⟨(f w).val, hmem w⟩, fun w₁ w₂ hw => ?_⟩, fun a b hab => ?_⟩
    · apply f.injective
      ext
      exact congrArg (Fin.val (n := n)) hw
    · rcases hf a b hab with ⟨_, _, h⟩
      exact h
  · -- Edge sets are in bijection via `Sym2.map emb`.
    have hcard : G'.edgeFinset.card = G.edgeFinset.card := by
      have himg : G'.edgeFinset = G.edgeFinset.image (Sym2.map emb) := by
        ext e
        induction e using Sym2.ind with
        | _ a b =>
          simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image]
          constructor
          · rintro ⟨ha, hb, hab⟩
            refine ⟨s(⟨a.val, ha⟩, ⟨b.val, hb⟩), hab, ?_⟩
            simp [emb]
          · rintro ⟨e₀, he₀, heq⟩
            induction e₀ using Sym2.ind with
            | _ x y =>
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨x.isLt, y.isLt, he₀⟩
              · exact ⟨y.isLt, x.isLt, G.symm.symm _ _ he₀⟩
      rw [himg, Finset.card_image_of_injective _ (Sym2.map.injective emb.injective)]
    rw [← coe_edgeFinset G', Set.ncard_coe_finset, ← coe_edgeFinset G, Set.ncard_coe_finset, hcard]

/-! ### Cycle graphs `C4` and `C6` -/

/-- The 4-cycle `C_4` on `Fin 4`. -/
def C4 : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1) % 4 = v.val ∨ (v.val + 1) % 4 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel C4.Adj := fun u v => by unfold C4; dsimp; infer_instance

/-- The 6-cycle `C_6` on `Fin 6`. -/
def C6 : SimpleGraph (Fin 6) where
  Adj u v := (u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance : DecidableRel C6.Adj := fun u v => by unfold C6; dsimp; infer_instance

lemma C4_bipartite : IsBipartite C4 :=
  ⟨fun u => u.val % 2 == 1, fun u v h => by fin_cases u <;> fin_cases v <;> simp [C4] at h ⊢⟩

lemma C6_bipartite : IsBipartite C6 :=
  ⟨fun u => u.val % 2 == 1, fun u v h => by fin_cases u <;> fin_cases v <;> simp [C6] at h ⊢⟩

lemma C4_connected : C4.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 4, C4.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := (1 : Fin 4)) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

lemma C6_connected : C6.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 6, C6.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := (1 : Fin 6)) (by decide)).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (v := (1 : Fin 6)) (by decide)).trans
        (Adj.reachable (v := (2 : Fin 6)) (by decide))).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (5 : Fin 6)) (by decide)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

lemma C4_hasCycle : HasCycle C4 := by
  refine ⟨0, Walk.cons (show C4.Adj 0 1 by decide)
    (Walk.cons (show C4.Adj 1 2 by decide)
    (Walk.cons (show C4.Adj 2 3 by decide)
    (Walk.cons (show C4.Adj 3 0 by decide) Walk.nil))), ?_⟩
  refine ⟨⟨⟨by simp⟩, by simp⟩, by simp⟩

lemma C6_hasCycle : HasCycle C6 := by
  refine ⟨0, Walk.cons (show C6.Adj 0 1 by decide)
    (Walk.cons (show C6.Adj 1 2 by decide)
    (Walk.cons (show C6.Adj 2 3 by decide)
    (Walk.cons (show C6.Adj 3 4 by decide)
    (Walk.cons (show C6.Adj 4 5 by decide)
    (Walk.cons (show C6.Adj 5 0 by decide) Walk.nil))))), ?_⟩
  refine ⟨⟨⟨by simp⟩, by simp⟩, by simp⟩

/-! ### Subdivided complete bipartite graphs `S2` (11 vertices) and `S3` (15 vertices) -/

/-- Edge relation for `S2` (1-subdivision of `K_{3,2}`):
- `0, 1, 2` = bases
- `3, 4` = centers
- `5 + 3*j + i` (`i < 3`, `j < 2`) = subdivision vertex joining base `i` and center `3 + j`. -/
def S2Adj (u v : Fin 11) : Prop :=
  (∃ (i : Fin 3) (j : Fin 2),
    (u.val = i.val ∧ v.val = 5 + 3 * j.val + i.val) ∨
    (u.val = 3 + j.val ∧ v.val = 5 + 3 * j.val + i.val) ∨
    (v.val = i.val ∧ u.val = 5 + 3 * j.val + i.val) ∨
    (v.val = 3 + j.val ∧ u.val = 5 + 3 * j.val + i.val))

instance : DecidableRel S2Adj := fun u v => by unfold S2Adj; infer_instance

def S2 : SimpleGraph (Fin 11) where
  Adj := S2Adj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨i, j, h1 | h2 | h3 | h4⟩
    · exact ⟨i, j, Or.inr (Or.inr (Or.inl h1))⟩
    · exact ⟨i, j, Or.inr (Or.inr (Or.inr h2))⟩
    · exact ⟨i, j, Or.inl h3⟩
    · exact ⟨i, j, Or.inr (Or.inl h4)⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

instance : DecidableRel S2.Adj := fun u v => by unfold S2; dsimp; infer_instance

/-- Edge relation for `S3` (1-subdivision of `K_{3,3}`):
- `0, 1, 2` = bases
- `3, 4, 5` = centers
- `6 + 3*j + i` (`i < 3`, `j < 3`) = subdivision vertex joining base `i` and center `3 + j`. -/
def S3Adj (u v : Fin 15) : Prop :=
  (∃ (i : Fin 3) (j : Fin 3),
    (u.val = i.val ∧ v.val = 6 + 3 * j.val + i.val) ∨
    (u.val = 3 + j.val ∧ v.val = 6 + 3 * j.val + i.val) ∨
    (v.val = i.val ∧ u.val = 6 + 3 * j.val + i.val) ∨
    (v.val = 3 + j.val ∧ u.val = 6 + 3 * j.val + i.val))

instance : DecidableRel S3Adj := fun u v => by unfold S3Adj; infer_instance

def S3 : SimpleGraph (Fin 15) where
  Adj := S3Adj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨i, j, h1 | h2 | h3 | h4⟩
    · exact ⟨i, j, Or.inr (Or.inr (Or.inl h1))⟩
    · exact ⟨i, j, Or.inr (Or.inr (Or.inr h2))⟩
    · exact ⟨i, j, Or.inl h3⟩
    · exact ⟨i, j, Or.inr (Or.inl h4)⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> omega⟩

instance : DecidableRel S3.Adj := fun u v => by unfold S3; dsimp; infer_instance

/-! ### Templates `J0` (21 vertices) and `K0` (30 vertices) -/

/-- Embedding of the first `S2` copy into `J0` (`Fin 21`). -/
def embJ1 : Fin 11 ↪ Fin 21 :=
  Fin.castLEEmb (by decide)

/-- Embedding of the second `S2` copy into `J0` (`Fin 21`):
shares bases `1, 2`, puts base `0` at `11`, centers at `12, 13`, subdivisions at `14..19`. -/
def embJ2Fn (x : Fin 11) : Fin 21 :=
  if x.val = 0 then ⟨11, by decide⟩
  else if x.val = 1 then ⟨1, by decide⟩
  else if x.val = 2 then ⟨2, by decide⟩
  else ⟨x.val + 9, by omega⟩

lemma embJ2Fn_injective : Function.Injective embJ2Fn := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [embJ2Fn] at h ⊢

def embJ2 : Fin 11 ↪ Fin 21 := ⟨embJ2Fn, embJ2Fn_injective⟩

/-- Proper 2-coloring of `J0`: `false` on bases/centers `{0..4, 11..13}`, `true` on
subdivisions `{5..10, 14..19}` and `λ = 20`. -/
def colorJ0 (u : Fin 21) : Bool :=
  (5 ≤ u.val ∧ u.val ≤ 10) ∨ 14 ≤ u.val

/-- The template graph `J0` on `Fin 21`. -/
def J0Adj (u v : Fin 21) : Prop :=
  (∃ a b : Fin 11, S2.Adj a b ∧ embJ1 a = u ∧ embJ1 b = v) ∨
  (∃ a b : Fin 11, S2.Adj a b ∧ embJ2 a = u ∧ embJ2 b = v) ∨
  (u.val = 20 ∧ (v.val = 0 ∨ v.val = 11)) ∨
  (v.val = 20 ∧ (u.val = 0 ∨ u.val = 11))

instance : DecidableRel J0Adj := fun u v => by unfold J0Adj; infer_instance

def J0 : SimpleGraph (Fin 21) where
  Adj := J0Adj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | h3 | h4
    · exact Or.inl ⟨b, a, S2.symm.symm _ _ hab, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨b, a, S2.symm.symm _ _ hab, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr h3))
    · exact Or.inr (Or.inr (Or.inl h4))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a, b, hab, hu, hv⟩ | ⟨a, b, hab, hu, hv⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact S2.loopless.irrefl a (embJ1.injective (hu.trans hv.symm) ▸ hab)
    · exact S2.loopless.irrefl a (embJ2.injective (hu.trans hv.symm) ▸ hab)
    · omega
    · omega
    · omega
    · omega⟩

lemma colorJ0_embJ1 (a : Fin 11) : colorJ0 (embJ1 a) = decide (5 ≤ a.val) := by
  have ha := a.isLt
  unfold colorJ0 embJ1
  by_cases h5 : 5 ≤ a.val <;> simp [h5] <;> omega

lemma colorJ0_embJ2 (a : Fin 11) : colorJ0 (embJ2 a) = decide (5 ≤ a.val) := by
  have ha := a.isLt
  unfold colorJ0 embJ2 embJ2Fn
  dsimp only [Function.Embedding.coeFn_mk]
  split_ifs <;> by_cases h5 : 5 ≤ a.val <;> simp [h5] <;> omega

lemma J0_color_proper : ∀ u v : Fin 21, J0.Adj u v → colorJ0 u ≠ colorJ0 v := by
  intro u v h
  rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩
  · rw [colorJ0_embJ1, colorJ0_embJ1]
    rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      (have hi := i.isLt; have hj := j.isLt; intro heq; rw [decide_eq_decide] at heq; omega)
  · rw [colorJ0_embJ2, colorJ0_embJ2]
    rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      (have hi := i.isLt; have hj := j.isLt; intro heq; rw [decide_eq_decide] at heq; omega)
  · simp [colorJ0, hu, hv]
  · simp [colorJ0, hu, hv]
  · simp [colorJ0, hu, hv]
  · simp [colorJ0, hu, hv]

/-- Embeddings of the two disjoint `S3` copies into `K0` (`Fin 30`). -/
def embK1 : Fin 15 ↪ Fin 30 := Fin.castLEEmb (by decide)

def embK2 : Fin 15 ↪ Fin 30 :=
  ⟨fun x => ⟨x.val + 15, by omega⟩, fun a b h => by ext; have := congrArg Fin.val h; dsimp at this; omega⟩

/-- Proper 2-coloring of `K0`: `S3^(1)` has bases/centers `false`, subdivisions `true`;
`S3^(2)` has bases/centers `true`, subdivisions `false`. The bridge `(3, 18)` connects
`false` (`3`) to `true` (`18`). -/
def colorK0 (u : Fin 30) : Bool :=
  (6 ≤ u.val ∧ u.val ≤ 14) ∨ (15 ≤ u.val ∧ u.val ≤ 20)

def K0Adj (u v : Fin 30) : Prop :=
  (∃ a b : Fin 15, S3.Adj a b ∧ embK1 a = u ∧ embK1 b = v) ∨
  (∃ a b : Fin 15, S3.Adj a b ∧ embK2 a = u ∧ embK2 b = v) ∨
  (u.val = 3 ∧ v.val = 18) ∨
  (u.val = 18 ∧ v.val = 3)

instance : DecidableRel K0Adj := fun u v => by unfold K0Adj; infer_instance

def K0 : SimpleGraph (Fin 30) where
  Adj := K0Adj
  symm := ⟨fun _ _ h => by
    rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | h3 | h4
    · exact Or.inl ⟨b, a, S3.symm.symm _ _ hab, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨b, a, S3.symm.symm _ _ hab, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h3.2, h3.1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h4.2, h4.1⟩))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨a, b, hab, hu, hv⟩ | ⟨a, b, hab, hu, hv⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact S3.loopless.irrefl a (embK1.injective (hu.trans hv.symm) ▸ hab)
    · exact S3.loopless.irrefl a (embK2.injective (hu.trans hv.symm) ▸ hab)
    · omega
    · omega⟩

lemma colorK0_embK1 (a : Fin 15) : colorK0 (embK1 a) = decide (6 ≤ a.val) := by
  have ha := a.isLt
  unfold colorK0 embK1
  by_cases h6 : 6 ≤ a.val
  · simp [h6]; omega
  · simp [h6]

lemma colorK0_embK2 (a : Fin 15) : colorK0 (embK2 a) = decide (a.val < 6) := by
  have ha := a.isLt
  unfold colorK0 embK2
  dsimp only [Function.Embedding.coeFn_mk]
  by_cases h6 : a.val < 6 <;> simp [h6] <;> omega

lemma K0_color_proper : ∀ u v : Fin 30, K0.Adj u v → colorK0 u ≠ colorK0 v := by
  intro u v h
  rcases h with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [colorK0_embK1, colorK0_embK1]
    rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      (have hi := i.isLt; have hj := j.isLt; intro heq; rw [decide_eq_decide] at heq; omega)
  · rw [colorK0_embK2, colorK0_embK2]
    rcases hab with ⟨i, j, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      (have hi := i.isLt; have hj := j.isLt; intro heq; rw [decide_eq_decide] at heq; omega)
  · simp [colorK0, hu, hv]
  · simp [colorK0, hu, hv]

/-! ### Admissible Quotients and Compressed Finite Graph Construction -/

/-- Admissible quotient map `q : Fin 21 → Fin 21` of `J0`. -/
def AdmissibleJ (q : Fin 21 → Fin 21) : Prop :=
  (∀ u v, q u = q v → colorJ0 u = colorJ0 v) ∧
  Function.Injective (q ∘ embJ1) ∧
  Function.Injective (q ∘ embJ2) ∧
  q ⟨0, by decide⟩ ≠ q ⟨11, by decide⟩

/-- Admissible quotient map `q : Fin 30 → Fin 30` of `K0`. -/
def AdmissibleK (q : Fin 30 → Fin 30) : Prop :=
  (∀ u v, q u = q v → colorK0 u = colorK0 v) ∧
  Function.Injective (q ∘ embK1) ∧
  Function.Injective (q ∘ embK2)

/-- Compressed vertex count of the image of `q : Fin N → Fin N`. -/
def imgCard {N : ℕ} (q : Fin N → Fin N) : ℕ :=
  (Finset.univ.image q).card

/-- Bijection from `Fin (imgCard q)` onto the image `Finset.univ.image q`. -/
noncomputable def imgEquiv {N : ℕ} (q : Fin N → Fin N) :
    Fin (imgCard q) ≃ (Finset.univ.image q : Finset (Fin N)) :=
  (Finset.orderIsoOfFin (Finset.univ.image q) rfl).toEquiv

/-- Surjective quotient projection `projMap q : Fin N → Fin (imgCard q)`. -/
noncomputable def projMap {N : ℕ} (q : Fin N → Fin N) (u : Fin N) : Fin (imgCard q) :=
  (imgEquiv q).symm ⟨q u, Finset.mem_image_of_mem q (Finset.mem_univ u)⟩

lemma projMap_eq_iff {N : ℕ} (q : Fin N → Fin N) (u v : Fin N) :
    projMap q u = projMap q v ↔ q u = q v := by
  simp [projMap, Subtype.mk.injEq]

lemma projMap_surjective {N : ℕ} (q : Fin N → Fin N) :
    Function.Surjective (projMap q) := by
  intro y
  have hy := ((imgEquiv q) y).property
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hy
  refine ⟨u, ?_⟩
  simp only [projMap]
  apply (imgEquiv q).injective
  simp only [Equiv.apply_symm_apply]
  exact Subtype.ext hu

/-- Quotient graph of `T` along a monochromatic map `q : Fin N → Fin N`. -/
noncomputable def quotGraph {N : ℕ} (T : SimpleGraph (Fin N)) (c : Fin N → Bool)
    (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (q : Fin N → Fin N) (hq : ∀ u v, q u = q v → c u = c v) :
    SimpleGraph (Fin (imgCard q)) where
  Adj x y := ∃ u v : Fin N, T.Adj u v ∧ projMap q u = x ∧ projMap q v = y
  symm := ⟨fun _ _ ⟨u, v, huv, hu, hv⟩ => ⟨v, u, T.symm.symm _ _ huv, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨u, v, huv, hu, hv⟩ =>
    hc u v huv (hq u v ((projMap_eq_iff q u v).mp (hu.trans hv.symm)))⟩

lemma quotGraph_bipartite {N : ℕ} {T : SimpleGraph (Fin N)} {c : Fin N → Bool}
    (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    {q : Fin N → Fin N} (hq : ∀ u v, q u = q v → c u = c v) :
    IsBipartite (quotGraph T c hc q hq) := by
  refine ⟨fun x => c (Classical.choose (projMap_surjective q x)), ?_⟩
  rintro x y ⟨u, v, huv, rfl, rfl⟩
  dsimp only
  have h1 : c (Classical.choose (projMap_surjective q (projMap q u))) = c u :=
    hq _ _ ((projMap_eq_iff q _ _).mp (Classical.choose_spec (projMap_surjective q (projMap q u))))
  have h2 : c (Classical.choose (projMap_surjective q (projMap q v))) = c v :=
    hq _ _ ((projMap_eq_iff q _ _).mp (Classical.choose_spec (projMap_surjective q (projMap q v))))
  rw [h1, h2]
  exact hc u v huv

lemma quotGraph_connected {N : ℕ} {T : SimpleGraph (Fin N)} {c : Fin N → Bool}
    (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (hTconn : T.Connected)
    {q : Fin N → Fin N} (hq : ∀ u v, q u = q v → c u = c v) :
    (quotGraph T c hc q hq).Connected := by
  haveI : Nonempty (Fin (imgCard q)) := hTconn.nonempty.map (projMap q)
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, rfl⟩ := projMap_surjective q x
  obtain ⟨v, rfl⟩ := projMap_surjective q y
  rcases hTconn u v with ⟨p⟩
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b d hab _ ih =>
    have hadj : (quotGraph T c hc q hq).Adj (projMap q a) (projMap q b) :=
      ⟨a, b, hab, rfl, rfl⟩
    exact hadj.reachable.trans ih

lemma hasCycle_of_injective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W ↪ V) (hf : ∀ u v, H.Adj u v → G.Adj (f u) (f v)) (hH : HasCycle H) :
    HasCycle G := by
  rcases hH with ⟨v, p, hp⟩
  let hom : H →g G := ⟨f, fun {a b} hab => hf a b hab⟩
  refine ⟨f v, p.map hom, ?_⟩
  exact hp.map f.injective

/-- `S2` contains an 8-cycle `0 - 5 - 3 - 6 - 1 - 9 - 4 - 8 - 0`. -/
lemma S2_hasCycle : HasCycle S2 := by
  have e01 : S2.Adj 0 5 := ⟨0, 0, Or.inl ⟨rfl, rfl⟩⟩
  have e12 : S2.Adj 5 3 := ⟨0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have e23 : S2.Adj 3 6 := ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e34 : S2.Adj 6 1 := ⟨1, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have e45 : S2.Adj 1 9 := ⟨1, 1, Or.inl ⟨rfl, rfl⟩⟩
  have e56 : S2.Adj 9 4 := ⟨1, 1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have e67 : S2.Adj 4 8 := ⟨0, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e78 : S2.Adj 8 0 := ⟨0, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  refine ⟨0, Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e34
    (Walk.cons e45 (Walk.cons e56 (Walk.cons e67 (Walk.cons e78 Walk.nil))))))), ?_⟩
  refine ⟨⟨⟨by simp⟩, by simp⟩, by simp⟩

/-- `S3` contains an 8-cycle `0 - 6 - 3 - 7 - 1 - 10 - 4 - 9 - 0`. -/
lemma S3_hasCycle : HasCycle S3 := by
  have e01 : S3.Adj 0 6 := ⟨0, 0, Or.inl ⟨rfl, rfl⟩⟩
  have e12 : S3.Adj 6 3 := ⟨0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have e23 : S3.Adj 3 7 := ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e34 : S3.Adj 7 1 := ⟨1, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have e45 : S3.Adj 1 10 := ⟨1, 1, Or.inl ⟨rfl, rfl⟩⟩
  have e56 : S3.Adj 10 4 := ⟨1, 1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have e67 : S3.Adj 4 9 := ⟨0, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have e78 : S3.Adj 9 0 := ⟨0, 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  refine ⟨0, Walk.cons e01 (Walk.cons e12 (Walk.cons e23 (Walk.cons e34
    (Walk.cons e45 (Walk.cons e56 (Walk.cons e67 (Walk.cons e78 Walk.nil))))))), ?_⟩
  refine ⟨⟨⟨by simp⟩, by simp⟩, by simp⟩

lemma S2_connected : S2.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 11, S2.Reachable 0 w := by
    intro w
    have h05 : S2.Reachable 0 5 := Adj.reachable ⟨0, 0, Or.inl ⟨rfl, rfl⟩⟩
    have h53 : S2.Reachable 5 3 := Adj.reachable ⟨0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    have h03 : S2.Reachable 0 3 := h05.trans h53
    have h08 : S2.Reachable 0 8 := Adj.reachable ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    have h84 : S2.Reachable 8 4 := Adj.reachable ⟨0, 1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    have h04 : S2.Reachable 0 4 := h08.trans h84
    fin_cases w
    · exact Reachable.refl _
    · exact (h03.trans (Adj.reachable (v := (6 : Fin 11)) ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)).trans
        (Adj.reachable ⟨1, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    · exact (h03.trans (Adj.reachable (v := (7 : Fin 11)) ⟨2, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)).trans
        (Adj.reachable ⟨2, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    · exact h03
    · exact h04
    · exact h05
    · exact h03.trans (Adj.reachable ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h03.trans (Adj.reachable ⟨2, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h08
    · exact h04.trans (Adj.reachable ⟨1, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h04.trans (Adj.reachable ⟨2, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
  exact (h0 u).symm.trans (h0 v)

lemma S3_connected : S3.Connected := by
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 15, S3.Reachable 0 w := by
    intro w
    have h06 : S3.Reachable 0 6 := Adj.reachable ⟨0, 0, Or.inl ⟨rfl, rfl⟩⟩
    have h03 : S3.Reachable 0 3 := h06.trans (Adj.reachable ⟨0, 0, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
    have h09 : S3.Reachable 0 9 := Adj.reachable ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
    have h04 : S3.Reachable 0 4 := h09.trans (Adj.reachable ⟨0, 1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
    have h012 : S3.Reachable 0 12 := Adj.reachable ⟨0, 2, Or.inl ⟨rfl, rfl⟩⟩
    have h05 : S3.Reachable 0 5 := h012.trans (Adj.reachable ⟨0, 2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩)
    fin_cases w
    · exact Reachable.refl _
    · exact (h03.trans (Adj.reachable (v := (7 : Fin 15)) ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)).trans
        (Adj.reachable ⟨1, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    · exact (h03.trans (Adj.reachable (v := (8 : Fin 15)) ⟨2, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)).trans
        (Adj.reachable ⟨2, 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
    · exact h03
    · exact h04
    · exact h05
    · exact h06
    · exact h03.trans (Adj.reachable ⟨1, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h03.trans (Adj.reachable ⟨2, 0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h09
    · exact h04.trans (Adj.reachable ⟨1, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h04.trans (Adj.reachable ⟨2, 1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h012
    · exact h05.trans (Adj.reachable ⟨1, 2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
    · exact h05.trans (Adj.reachable ⟨2, 2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
  exact (h0 u).symm.trans (h0 v)

lemma J0_connected : J0.Connected := by
  refine ⟨fun u v => ?_⟩
  have h1 : ∀ a b : Fin 11, J0.Reachable (embJ1 a) (embJ1 b) := by
    intro a b
    rcases S2_connected a b with ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (Adj.reachable (Or.inl ⟨x, y, hxy, rfl, rfl⟩)).trans ih
  have h2 : ∀ a b : Fin 11, J0.Reachable (embJ2 a) (embJ2 b) := by
    intro a b
    rcases S2_connected a b with ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (Adj.reachable (Or.inr (Or.inl ⟨x, y, hxy, rfl, rfl⟩))).trans ih
  have h0 : ∀ w : Fin 21, J0.Reachable 0 w := by
    intro w
    by_cases hw1 : w.val < 11
    · exact h1 0 ⟨w.val, hw1⟩
    · by_cases hw20 : w.val = 20
      · have : w = ⟨20, by decide⟩ := by ext; exact hw20
        rw [this]
        exact Adj.reachable (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
      · have h01 : J0.Reachable 0 1 := h1 0 1
        have heq1 : embJ2 ⟨1, by decide⟩ = (1 : Fin 21) := by decide
        have hw_img : ∃ a : Fin 11, embJ2 a = w := by
          fin_cases w <;> simp at hw1 hw20
          · exact ⟨0, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨4, by decide⟩
          · exact ⟨5, by decide⟩
          · exact ⟨6, by decide⟩
          · exact ⟨7, by decide⟩
          · exact ⟨8, by decide⟩
          · exact ⟨9, by decide⟩
          · exact ⟨10, by decide⟩
        rcases hw_img with ⟨a, rfl⟩
        exact h01.trans (heq1 ▸ h2 ⟨1, by decide⟩ a)
  exact (h0 u).symm.trans (h0 v)

lemma K0_connected : K0.Connected := by
  refine ⟨fun u v => ?_⟩
  have h1 : ∀ a b : Fin 15, K0.Reachable (embK1 a) (embK1 b) := by
    intro a b
    rcases S3_connected a b with ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (Adj.reachable (Or.inl ⟨x, y, hxy, rfl, rfl⟩)).trans ih
  have h2 : ∀ a b : Fin 15, K0.Reachable (embK2 a) (embK2 b) := by
    intro a b
    rcases S3_connected a b with ⟨p⟩
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (Adj.reachable (Or.inr (Or.inl ⟨x, y, hxy, rfl, rfl⟩))).trans ih
  have h0 : ∀ w : Fin 30, K0.Reachable 0 w := by
    intro w
    by_cases hw : w.val < 15
    · exact h1 0 ⟨w.val, hw⟩
    · have h03 : K0.Reachable 0 3 := h1 0 3
      have h318 : K0.Reachable 3 18 := Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have heq : embK2 ⟨3, by decide⟩ = (18 : Fin 30) := by decide
      have hw' : w.val - 15 < 15 := by omega
      have hweq : embK2 ⟨w.val - 15, hw'⟩ = w := by ext; simp [embK2]; omega
      rw [← hweq]
      exact (h03.trans h318).trans (heq ▸ h2 ⟨3, by decide⟩ ⟨w.val - 15, hw'⟩)
  exact (h0 u).symm.trans (h0 v)

/-- The finite index type of our forbidden family `F = {C4, C6} ∪ J ∪ K`. -/
abbrev FamilyIdx : Type :=
  Unit ⊕ Unit ⊕ {q : Fin 21 → Fin 21 // AdmissibleJ q} ⊕ {q : Fin 30 → Fin 30 // AdmissibleK q}

noncomputable instance : Fintype FamilyIdx := by
  classical
  infer_instance

/-- Vertex count of each member of the forbidden family. -/
noncomputable def familyOrder : FamilyIdx → ℕ
  | Sum.inl () => 4
  | Sum.inr (Sum.inl ()) => 6
  | Sum.inr (Sum.inr (Sum.inl q)) => imgCard q.1
  | Sum.inr (Sum.inr (Sum.inr q)) => imgCard q.1

/-- The forbidden graph associated with each index `i : FamilyIdx`. -/
noncomputable def familyGraph : ∀ i : FamilyIdx, SimpleGraph (Fin (familyOrder i))
  | Sum.inl () => C4
  | Sum.inr (Sum.inl ()) => C6
  | Sum.inr (Sum.inr (Sum.inl q)) => quotGraph J0 colorJ0 J0_color_proper q.1 q.2.1
  | Sum.inr (Sum.inr (Sum.inr q)) => quotGraph K0 colorK0 K0_color_proper q.1 q.2.1

/-- Every member of the forbidden family is connected, bipartite, and contains a cycle. -/
lemma familyGraph_props (i : FamilyIdx) :
    (familyGraph i).Connected ∧ IsBipartite (familyGraph i) ∧ HasCycle (familyGraph i) := by
  match i with
  | Sum.inl () => exact ⟨C4_connected, C4_bipartite, C4_hasCycle⟩
  | Sum.inr (Sum.inl ()) => exact ⟨C6_connected, C6_bipartite, C6_hasCycle⟩
  | Sum.inr (Sum.inr (Sum.inl ⟨q, hq⟩)) =>
    refine ⟨quotGraph_connected J0_color_proper J0_connected hq.1,
            quotGraph_bipartite J0_color_proper hq.1, ?_⟩
    have hinj : Function.Injective (projMap q ∘ embJ1) := fun a b hab =>
      hq.2.1 ((projMap_eq_iff q _ _).mp hab)
    exact hasCycle_of_injective_hom ⟨projMap q ∘ embJ1, hinj⟩
      (fun u v huv => ⟨embJ1 u, embJ1 v, Or.inl ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩)
      S2_hasCycle
  | Sum.inr (Sum.inr (Sum.inr ⟨q, hq⟩)) =>
    refine ⟨quotGraph_connected K0_color_proper K0_connected hq.1,
            quotGraph_bipartite K0_color_proper hq.1, ?_⟩
    have hinj : Function.Injective (projMap q ∘ embK1) := fun a b hab =>
      hq.2.1 ((projMap_eq_iff q _ _).mp hab)
    exact hasCycle_of_injective_hom ⟨projMap q ∘ embK1, hinj⟩
      (fun u v huv => ⟨embK1 u, embK1 v, Or.inl ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩)
      S3_hasCycle

/-- Canonical quotient factorization helper: any graph homomorphism `φ : T → G` whose fibers
are monochromatic factors injectively through `quotGraph T` for its minimum-representative map. -/
noncomputable def fiberRep {N : ℕ} {V : Type*} [DecidableEq V] (φ : Fin N → V) (u : Fin N) : Fin N :=
  (Finset.univ.filter (fun w : Fin N => φ w = φ u)).min'
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩

lemma fiberRep_eq_iff {N : ℕ} {V : Type*} [DecidableEq V] (φ : Fin N → V) (u v : Fin N) :
    fiberRep φ u = fiberRep φ v ↔ φ u = φ v := by
  constructor
  · intro h
    have hu : fiberRep φ u ∈ Finset.univ.filter (fun w : Fin N => φ w = φ u) :=
      Finset.min'_mem (Finset.univ.filter (fun w : Fin N => φ w = φ u)) _
    have hv : fiberRep φ v ∈ Finset.univ.filter (fun w : Fin N => φ w = φ v) :=
      Finset.min'_mem (Finset.univ.filter (fun w : Fin N => φ w = φ v)) _
    have hu' : φ (fiberRep φ u) = φ u := (Finset.mem_filter.mp hu).2
    have hv' : φ (fiberRep φ v) = φ v := (Finset.mem_filter.mp hv).2
    rw [← hu', h, hv']
  · intro h
    simp only [fiberRep, h]

lemma contains_quotGraph_of_hom {N : ℕ} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {T : SimpleGraph (Fin N)} {c : Fin N → Bool}
    (hc : ∀ u v, T.Adj u v → c u ≠ c v)
    (φ : Fin N → V)
    (hφ_adj : ∀ u v, T.Adj u v → G.Adj (φ u) (φ v))
    (hφ_col : ∀ u v, φ u = φ v → c u = c v) :
    ContainsSubgraph G
      (quotGraph T c hc (fiberRep φ) (fun u v h => hφ_col u v ((fiberRep_eq_iff φ u v).mp h))) := by
  let q := fiberRep φ
  have hq : ∀ u v, q u = q v → c u = c v := fun u v h => hφ_col u v ((fiberRep_eq_iff φ u v).mp h)
  let f : Fin (imgCard q) → V := fun x => φ (Classical.choose (projMap_surjective q x))
  have hf_eq : ∀ u : Fin N, f (projMap q u) = φ u := by
    intro u
    exact (fiberRep_eq_iff φ _ _).mp
      ((projMap_eq_iff q _ _).mp (Classical.choose_spec (projMap_surjective q (projMap q u))))
  have hfinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨u, rfl⟩ := projMap_surjective q x
    obtain ⟨v, rfl⟩ := projMap_surjective q y
    rw [hf_eq, hf_eq] at hxy
    exact (projMap_eq_iff q u v).mpr ((fiberRep_eq_iff φ u v).mpr hxy)
  refine ⟨⟨f, hfinj⟩, ?_⟩
  rintro x y ⟨u, v, huv, rfl, rfl⟩
  change G.Adj (f (projMap q u)) (f (projMap q v))
  rw [hf_eq, hf_eq]
  exact hφ_adj u v huv

end Erdos575
