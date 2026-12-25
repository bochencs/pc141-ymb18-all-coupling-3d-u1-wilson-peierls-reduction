module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-!
# Sharpened Section-5 Peierls Multiplier and `K_* = 14.60` String-Tension Threshold for 3D `U(1)`

Self-contained Lean 4.35.0 + Mathlib `v4.35.0` formalization for `PC-141` (`YM-B18`:
*3D `U(1)` Wilson-action confinement at every coupling*), proving from first principles:

1. **Part I (`Bernoulli`)**: Finite product Bernoulli expectations `berAvg`, union bounds, and
   exact cylinder probabilities `berAvg_subset_indicator` / `berAvg_subset_le`.
2. **Part II (`Animals`)**: Greedy port-code exploration of connected subgraphs in bounded-degree
   simple graphs, proving the exact lattice-animal bound `(e * D) ^ (n - 1)` with zero external
   axioms or hypotheses.
3. **Part III (`PeierlsDecoupled`, Theorem 1)**: Root-step decoupled animal generating-function
   bound `peierls_parts_max`, replacing `8 * e * V * d * q` by `2 * max (2 * V) (e * d) * q` while
   preserving `2 ^ I.card`, reducing the Section-5 Peierls Debye multiplier `m = 6 → 3`
   (`K_* = 377.38 → 53.76`).
4. **Part IV (`PlaquetteProjection`, Theorem 2)**: 3D coarse-to-fine cubical face incidence
   (`mu_max ≤ 2`, overlap coarse distance `r_ov = 1`), pairwise disjointness of witness fine
   plaquette projections `F_P ⊆ D` across distinct `r'`-components (`1 ≤ r'`), cardinality lower
   bound `|P| ≤ 2 |F_P|`, and direct fine-plaquette Peierls bound `peierls_parts_plaquette` with
   drop-in rate `ε_sharp = √(4 F_max max(V, e (2 r' + 1)^3)) · √δ`, reducing the Section-5 Peierls
   Debye multiplier `m = 3 → 3/2` (`K_* = 53.76 → 14.60`, the physical 3D Debye-volume defect
   threshold `δ · m̃^{-3} = 1`).
5. **Part V (`SaddleAndThresholds`, Theorems 3 & 4)**: Exact saddle bijection `K(t) = e^t / (2t)`,
   strict monotonicity of `F_sp` and `G_sp` on `(1, ∞)`, Taylor-certified root enclosures and
   positive margins at `K_* = 377.38` (`m = 6`), `K_* = 53.76` (`m = 3`), and `K_* = 14.60`
   (`m = 3/2`), and asymptotic divergence `log ε_sharp → -∞` / `η_T^sharp → 0` for every
   `K > 14.60`.
6. **Part VI (`AllCouplingConsequences`, Theorem 5)**: All-coupling area-law deduction from
   `K_* = 14.60`, explicit weak-coupling string-tension ratio `> 5 * exp(904.9039 * β)`, and
   `> 261×` reduction of the intermediate-coupling binding scale `τ_bind`.
-/

namespace YMB18

open Finset Real Filter Topology

/-! ## Part I: Finite Product Bernoulli Expectations and Cylinder Bounds -/

section Bernoulli

variable {α : Type*}

/-- Expectation of `F : Finset α → ℝ` under the product Bernoulli law `Ber(δ)^{⊗ S}`. -/
def berAvg (δ : ℝ) (S : Finset α) (F : Finset α → ℝ) : ℝ :=
  ∑ D ∈ S.powerset, δ ^ D.card * (1 - δ) ^ (S.card - D.card) * F D

theorem berAvg_empty (δ : ℝ) (F : Finset α → ℝ) :
    berAvg δ (∅ : Finset α) F = F ∅ := by
  simp [berAvg]

theorem berAvg_congr {δ : ℝ} {S : Finset α} {F G : Finset α → ℝ}
    (h : ∀ D ⊆ S, F D = G D) : berAvg δ S F = berAvg δ S G := by
  unfold berAvg
  exact sum_congr rfl fun D hD => by rw [h D (mem_powerset.1 hD)]

theorem berAvg_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {S : Finset α}
    {F : Finset α → ℝ} (hF : ∀ D ⊆ S, 0 ≤ F D) : 0 ≤ berAvg δ S F := by
  unfold berAvg
  refine sum_nonneg fun D hD => ?_
  have hsub : 0 ≤ 1 - δ := sub_nonneg.2 h1
  exact mul_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hsub _))
    (hF D (mem_powerset.1 hD))

theorem berAvg_mono {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {S : Finset α}
    {F G : Finset α → ℝ} (hFG : ∀ D ⊆ S, F D ≤ G D) : berAvg δ S F ≤ berAvg δ S G := by
  unfold berAvg
  refine sum_le_sum fun D hD => ?_
  have hsub : 0 ≤ 1 - δ := sub_nonneg.2 h1
  exact mul_le_mul_of_nonneg_left (hFG D (mem_powerset.1 hD))
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hsub _))

theorem berAvg_sum {ι : Type*} (δ : ℝ) (S : Finset α) (I : Finset ι)
    (f : ι → Finset α → ℝ) :
    berAvg δ S (fun D => ∑ i ∈ I, f i D) = ∑ i ∈ I, berAvg δ S (f i) := by
  unfold berAvg
  simp_rw [mul_sum]
  exact sum_comm

theorem berAvg_le_sum {ι : Type*} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {S : Finset α}
    (I : Finset ι) {F : Finset α → ℝ} (f : ι → Finset α → ℝ)
    (h : ∀ D ⊆ S, F D ≤ ∑ i ∈ I, f i D) :
    berAvg δ S F ≤ ∑ i ∈ I, berAvg δ S (f i) := by
  rw [← berAvg_sum]
  exact berAvg_mono h0 h1 h

section DecidableBernoulli

variable [DecidableEq α]

theorem berAvg_insert (δ : ℝ) {p : α} {S : Finset α} (hp : p ∉ S) (F : Finset α → ℝ) :
    berAvg δ (insert p S) F =
      (1 - δ) * berAvg δ S F + δ * berAvg δ S (fun D => F (insert p D)) := by
  unfold berAvg
  rw [powerset_insert, sum_union (disjoint_left.2 fun D hD1 hD2 => by
    obtain ⟨E, hE, rfl⟩ := mem_image.1 hD2
    exact hp ((mem_powerset.1 hD1) (mem_insert_self p E)))]
  have hcardS : (insert p S).card = S.card + 1 := card_insert_of_notMem hp
  have hleft :
      ∑ D ∈ S.powerset, δ ^ D.card * (1 - δ) ^ ((insert p S).card - D.card) * F D =
        (1 - δ) * ∑ D ∈ S.powerset, δ ^ D.card * (1 - δ) ^ (S.card - D.card) * F D := by
    rw [mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have hle : D.card ≤ S.card := card_le_card (mem_powerset.1 hD)
    have hsub : (insert p S).card - D.card = (S.card - D.card) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have hinj : Set.InjOn (insert p) (S.powerset : Set (Finset α)) := by
    intro D1 hD1 D2 hD2 heq
    have hp1 : p ∉ D1 := fun h => hp ((mem_powerset.1 hD1) h)
    have hp2 : p ∉ D2 := fun h => hp ((mem_powerset.1 hD2) h)
    simpa [erase_insert hp1, erase_insert hp2] using congrArg (fun X => X.erase p) heq
  have hright :
      ∑ D ∈ S.powerset.image (insert p),
          δ ^ D.card * (1 - δ) ^ ((insert p S).card - D.card) * F D =
        δ * ∑ D ∈ S.powerset, δ ^ D.card * (1 - δ) ^ (S.card - D.card) * F (insert p D) := by
    rw [sum_image hinj, mul_sum]
    refine sum_congr rfl fun D hD => ?_
    have hpD : p ∉ D := fun h => hp ((mem_powerset.1 hD) h)
    have hcD : (insert p D).card = D.card + 1 := card_insert_of_notMem hpD
    have hsub : (insert p S).card - (insert p D).card = S.card - D.card := by omega
    rw [hsub, hcD, pow_succ]
    ring
  rw [hleft, hright]

/-- Exact cylinder expectation: `P_D(A ⊆ D) = δ^{|A|}` if `A ⊆ S`, and `0` otherwise. -/
theorem berAvg_subset_indicator (δ : ℝ) (S A : Finset α) :
    berAvg δ S (fun D => if A ⊆ D then (1 : ℝ) else 0) =
      if A ⊆ S then δ ^ A.card else 0 := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    rw [berAvg_empty]
    by_cases hA : A = ∅
    · subst hA; simp
    · have : ¬A ⊆ ∅ := fun h => hA (subset_empty.1 h)
      simp [this]
  | @insert p S hp ih =>
    rw [berAvg_insert δ hp]
    have hcongr : berAvg δ S (fun D => if A ⊆ insert p D then (1 : ℝ) else 0) =
        berAvg δ S (fun D => if A.erase p ⊆ D then (1 : ℝ) else 0) :=
      berAvg_congr fun D _ => by simp only [subset_insert_iff]
    rw [hcongr, ih, ih]
    by_cases hpA : p ∈ A
    · have hAS : ¬A ⊆ S := fun h => hp (h hpA)
      have hcard : A.card = (A.erase p).card + 1 := (card_erase_add_one hpA).symm
      simp only [hAS, ite_false, mul_zero, zero_add, subset_insert_iff]
      split_ifs with h
      · rw [hcard, pow_succ]; ring
      · simp
    · rw [erase_eq_of_notMem hpA]
      have hiff : A ⊆ insert p S ↔ A ⊆ S := by
        rw [subset_insert_iff, erase_eq_of_notMem hpA]
      simp only [hiff]
      split_ifs <;> ring

/-- For `δ ≥ 0`, `P_D(A ⊆ D) ≤ δ^{|A|}` for every finite set `A`. -/
theorem berAvg_subset_le {δ : ℝ} (h0 : 0 ≤ δ) (S A : Finset α) :
    berAvg δ S (fun D => if A ⊆ D then (1 : ℝ) else 0) ≤ δ ^ A.card := by
  rw [berAvg_subset_indicator]
  split_ifs
  · exact le_rfl
  · exact pow_nonneg h0 _

end DecidableBernoulli

end Bernoulli

/-! ## Part II: Unconditional Greedy Port-Code Lattice-Animal Bound `(e * D) ^ (n - 1)` -/

section Animals

/-- Two vertices joined by a path of `G` remaining inside `Y`. -/
def JoinedIn {V : Type*} (G : SimpleGraph V) (Y : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun u v => G.Adj u v ∧ u ∈ Y ∧ v ∈ Y

/-- A finite vertex set `S` is connected in `G` if every pair of vertices in `S` is joined in `S`. -/
def IsConnSet {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, JoinedIn G S x y

theorem exists_exit {α : Type*} {r : α → α → Prop} {P : α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : P a) (hb : ¬P b) :
    ∃ x y, r x y ∧ P x ∧ ¬P y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c _ hbc ih =>
    by_cases hP : P b
    · exact ⟨b, c, hbc, hP, hb⟩
    · exact ih hP

namespace Explore

section Greedy

variable {V : Type*} [DecidableEq V] {D : ℕ} (port : V → Fin D → V)
  (S : Finset V) (v : V)

def tgt (L : List V) (c : ℕ) : V :=
  if h : 0 < D then port (L.getD (c / D) v) ⟨c % D, Nat.mod_lt _ h⟩ else v

def codes (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) : Finset ℕ :=
  (range (L.length * D)).filter fun c =>
    tgt port v L c ∈ S ∧ tgt port v L c ∉ L ∧ G.Adj (L.getD (c / D) v) (tgt port v L c)

def step (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) : List V :=
  if h : (codes port S v G L).Nonempty then
    L ++ [tgt port v L ((codes port S v G L).min' h)]
  else L

def pre (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → List V
  | 0 => [v]
  | k + 1 => step port S v G (pre G k)

def cs (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  if h : (codes port S v G (pre port S v G k)).Nonempty then
    (codes port S v G (pre port S v G k)).min' h
  else 0

omit [DecidableEq V] in
theorem tgt_code (L : List V) (j : ℕ) (i : Fin D) :
    tgt port v L (j * D + i) = port (L.getD j v) i := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [tgt, dite_eq_left hD]
  congr 2
  · rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt i.isLt, add_zero]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

omit [DecidableEq V] in
theorem tgt_append {L : List V} (L' : List V) {c : ℕ} (hc : c < L.length * D) :
    tgt port v (L ++ L') c = tgt port v L c := by
  by_cases hD : 0 < D
  · simp only [tgt, dite_eq_left hD]
    rw [List.getD_append _ _ _ _ ((Nat.div_lt_iff_lt_mul hD).2 hc)]
  · simp [tgt, hD]

omit [DecidableEq V] in
theorem code_div (j : ℕ) (i : Fin D) : (j * D + i) / D = j := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt i.isLt, add_zero]

omit [DecidableEq V] in
theorem getD_append_of_lt {L : List V} (L' : List V) {c : ℕ} (hc : c < L.length * D) :
    (L ++ L').getD (c / D) v = L.getD (c / D) v := by
  have hD : 0 < D := Nat.pos_of_ne_zero fun h => by simp [h] at hc
  exact List.getD_append _ _ _ _ ((Nat.div_lt_iff_lt_mul hD).2 hc)

theorem lt_of_mem_codes {G : SimpleGraph V} [DecidableRel G.Adj] {L : List V} {c : ℕ}
    (hc : c ∈ codes port S v G L) : c < L.length * D :=
  mem_range.1 (mem_filter.1 hc).1

theorem pre_succ {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : (codes port S v G (pre port S v G k)).Nonempty) :
    pre port S v G (k + 1) =
      pre port S v G k ++ [tgt port v (pre port S v G k) (cs port S v G k)] := by
  simp only [pre, step, dite_eq_left h, cs]

theorem cs_mem {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : (codes port S v G (pre port S v G k)).Nonempty) :
    cs port S v G k ∈ codes port S v G (pre port S v G k) := by
  simp only [cs, dite_eq_left h]
  exact min'_mem _ h

variable {port S v}

theorem codes_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) {L : List V} (hL : ∀ x ∈ L, x ∈ S)
    (hvL : v ∈ L) {w : V} (hwS : w ∈ S) (hwL : w ∉ L) :
    (codes port S v G L).Nonempty := by
  obtain ⟨x, y, ⟨hxy, -, hyS⟩, hxL, hyL⟩ :=
    exists_exit (P := (· ∈ L)) (hS v (hL v hvL) w hwS) hvL hwL
  obtain ⟨i, hi⟩ := hport x y hxy
  have hj : L.idxOf x < L.length := List.idxOf_lt_length_iff.2 hxL
  have hx : L.getD (L.idxOf x) v = x := by
    rw [List.getD_eq_getElem _ _ hj, List.getElem_idxOf]
  have ht : tgt port v L (L.idxOf x * D + i) = y := by rw [tgt_code, hx, hi]
  refine ⟨L.idxOf x * D + i, mem_filter.2 ⟨mem_range.2 ?_, ?_⟩⟩
  · calc L.idxOf x * D + i < L.idxOf x * D + D := by omega
      _ = (L.idxOf x + 1) * D := by ring
      _ ≤ L.length * D := Nat.mul_le_mul_right _ hj
  · rw [ht, code_div, hx]
    exact ⟨hyS, hyL, hxy⟩

theorem pre_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) :
    ∀ k < S.card, (pre port S v G k).length = k + 1 ∧ (pre port S v G k).Nodup ∧
      (∀ x ∈ pre port S v G k, x ∈ S) ∧ v ∈ pre port S v G k ∧
      (k + 1 < S.card → (codes port S v G (pre port S v G k)).Nonempty) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, List.nodup_singleton v, fun x hx => by simp_all [pre], by simp [pre],
      fun h => ?_⟩
    obtain ⟨w, hwS, hwv⟩ := exists_mem_ne (by omega : 1 < S.card) v
    exact codes_nonempty hport hS (L := [v]) (fun x hx => by simp_all) (by simp) hwS
      (by simpa using hwv)
  | succ k ih =>
    intro hk
    obtain ⟨hlen, hnd, hsub, hvk, hne⟩ := ih (by omega)
    have hcode := mem_filter.1 (cs_mem port S v (hne hk))
    rw [pre_succ port S v (hne hk)]
    have hlen' :
        (pre port S v G k ++ [tgt port v (pre port S v G k) (cs port S v G k)]).length =
        k + 1 + 1 := by simp [hlen]
    have hsub' :
        ∀ x ∈ pre port S v G k ++ [tgt port v (pre port S v G k) (cs port S v G k)], x ∈ S := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hsub x hx
      · rw [List.mem_singleton.1 hx]; exact hcode.2.1
    have hnd' :
        (pre port S v G k ++ [tgt port v (pre port S v G k) (cs port S v G k)]).Nodup :=
      List.nodup_append.2 ⟨hnd, List.nodup_singleton _, fun a ha b hb => by
        rw [List.mem_singleton.1 hb]; exact fun h => hcode.2.2.1 (h ▸ ha)⟩
    refine ⟨hlen', hnd', hsub', List.mem_append_left _ hvk, fun h => ?_⟩
    have hcard :
        (pre port S v G k ++ [tgt port v (pre port S v G k) (cs port S v G k)]).toFinset.card
        < S.card := by
      rw [List.toFinset_card_of_nodup hnd', hlen']; exact h
    obtain ⟨w, hwS, hwL⟩ := exists_mem_notMem_of_card_lt_card hcard
    exact codes_nonempty hport hS hsub' (List.mem_append_left _ hvk) hwS
      (fun h => hwL (List.mem_toFinset.2 h))

theorem cs_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) {k : ℕ} (hk : k + 1 < S.card) :
    cs port S v G k < (k + 1) * D := by
  obtain ⟨hlen, -, -, -, hne⟩ := pre_spec hport hS hv k (by omega)
  have := lt_of_mem_codes port S v (cs_mem port S v (hne hk))
  rwa [hlen] at this

theorem cs_le {G : SimpleGraph V} [DecidableRel G.Adj] {k c : ℕ}
    (hc : c ∈ codes port S v G (pre port S v G k)) : cs port S v G k ≤ c := by
  have hne : (codes port S v G (pre port S v G k)).Nonempty := ⟨c, hc⟩
  rw [cs, dite_eq_left hne]
  exact min'_le _ _ hc

theorem cs_lt_cs {G : SimpleGraph V} [DecidableRel G.Adj]
    (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) {k : ℕ} (hk : k + 2 < S.card) :
    cs port S v G k < cs port S v G (k + 1) := by
  obtain ⟨hlen, -, -, -, hne⟩ := pre_spec hport hS hv k (by omega)
  obtain ⟨-, -, -, -, hne'⟩ := pre_spec hport hS hv (k + 1) (by omega)
  have hc' := mem_filter.1 (cs_mem port S v (hne' (by omega)))
  rw [pre_succ port S v (hne (by omega))] at hc'
  obtain ⟨_, hcS, hcL, hcE⟩ := hc'
  by_cases hc : cs port S v G (k + 1) < (pre port S v G k).length * D
  · rw [tgt_append port v _ hc] at hcS hcL hcE
    rw [getD_append_of_lt v _ hc] at hcE
    have hmem : cs port S v G (k + 1) ∈ codes port S v G (pre port S v G k) :=
      mem_filter.2 ⟨mem_range.2 hc, hcS, fun h => hcL (List.mem_append_left _ h), hcE⟩
    refine lt_of_le_of_ne (cs_le hmem) fun heq => hcL ?_
    rw [← heq]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · calc cs port S v G k < (k + 1) * D := cs_lt hport hS hv (by omega)
      _ = (pre port S v G k).length * D := by rw [hlen]
      _ ≤ cs port S v G (k + 1) := not_lt.1 hc

end Greedy

section Decode

variable {V : Type*} [DecidableEq V] {D : ℕ} (port : V → Fin D → V) (v : V)

def nextCode (C : Finset ℕ) (a : ℕ) : ℕ :=
  if h : (C.filter (a < ·)).Nonempty then (C.filter (a < ·)).min' h else 0

def dcode (C : Finset ℕ) : ℕ → ℕ
  | 0 => if h : C.Nonempty then C.min' h else 0
  | k + 1 => nextCode C (dcode C k)

def dpre (C : Finset ℕ) : ℕ → List V
  | 0 => [v]
  | k + 1 => dpre C k ++ [tgt port v (dpre C k) (dcode C k)]

omit [DecidableEq V] in
theorem dcode_eq {f : ℕ → ℕ} {m : ℕ} (hf : ∀ i j, i < j → j < m → f i < f j) :
    ∀ k < m, dcode ((range m).image f) k = f k := by
  intro k
  induction k with
  | zero =>
    intro hm
    have hne : ((range m).image f).Nonempty := ⟨f 0, mem_image.2 ⟨0, mem_range.2 hm, rfl⟩⟩
    simp only [dcode, dite_eq_left hne]
    refine le_antisymm (min'_le _ _ (mem_image.2 ⟨0, mem_range.2 hm, rfl⟩))
      (le_min' _ _ _ fun y hy => ?_)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact le_rfl
    · exact (hf 0 j hj0 (mem_range.1 hj)).le
  | succ k ih =>
    intro hm
    rw [show dcode ((range m).image f) (k + 1) = nextCode ((range m).image f)
      (dcode ((range m).image f) k) from rfl, ih (by omega)]
    have hmem : f (k + 1) ∈ ((range m).image f).filter (f k < ·) :=
      mem_filter.2 ⟨mem_image.2 ⟨k + 1, mem_range.2 hm, rfl⟩, hf k (k + 1) (by omega) hm⟩
    have hne : (((range m).image f).filter (f k < ·)).Nonempty := ⟨_, hmem⟩
    rw [nextCode, dite_eq_left hne]
    refine le_antisymm (min'_le _ _ hmem) (le_min' _ _ _ fun y hy => ?_)
    obtain ⟨hy, hky⟩ := mem_filter.1 hy
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    have hjk : k < j := by
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h' | h'
      · exact absurd (hf j k h' (by omega)) (not_lt.2 hky.le)
      · exact absurd hky (by rw [h']; exact lt_irrefl _)
    rcases (Nat.succ_le_of_lt hjk).lt_or_eq with h' | h'
    · exact (hf (k + 1) j h' (mem_range.1 hj)).le
    · rw [← h']

def enc (port : V → Fin D → V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (S : Finset V) : Finset ℕ :=
  (range (S.card - 1)).image (cs port S v G)

theorem cs_strictMono {G : SimpleGraph V} [DecidableRel G.Adj] {port : V → Fin D → V}
    {S : Finset V} {v : V} (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) :
    ∀ i j, i < j → j < S.card - 1 → cs port S v G i < cs port S v G j := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact cs_lt_cs hport hS hv (by omega)
  | succ j _ ih => exact (ih (by omega)).trans (cs_lt_cs hport hS hv (by omega))

theorem dpre_eq_pre {G : SimpleGraph V} [DecidableRel G.Adj] {port : V → Fin D → V}
    {S : Finset V} {v : V} (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) :
    ∀ k < S.card, dpre port v (enc port G v S) k = pre port S v G k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    obtain ⟨-, -, -, -, hne⟩ := pre_spec hport hS hv k (by omega)
    rw [pre_succ port S v (hne hk), dpre, ih (by omega), enc,
      dcode_eq (cs_strictMono hport hS hv) k (by omega)]

theorem eq_toFinset_pre {G : SimpleGraph V} [DecidableRel G.Adj] {port : V → Fin D → V}
    {S : Finset V} {v : V} (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) :
    S = (pre port S v G (S.card - 1)).toFinset := by
  have hpos : 0 < S.card := card_pos.2 ⟨v, hv⟩
  obtain ⟨hlen, hnd, hsub, -, -⟩ := pre_spec hport hS hv (S.card - 1) (by omega)
  refine (eq_of_subset_of_card_le (fun x hx => hsub x (List.mem_toFinset.1 hx)) ?_).symm
  rw [List.toFinset_card_of_nodup hnd, hlen]
  omega

theorem eq_of_enc_eq {G : SimpleGraph V} [DecidableRel G.Adj] {port : V → Fin D → V}
    {S S' : Finset V} {v : V} (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) (hS' : IsConnSet G S') (hv' : v ∈ S')
    (hcard : S.card = S'.card) (h : enc port G v S = enc port G v S') : S = S' := by
  have hpos : 0 < S.card := card_pos.2 ⟨v, hv⟩
  rw [eq_toFinset_pre hport hS hv, eq_toFinset_pre hport hS' hv',
    ← dpre_eq_pre hport hS hv _ (by omega), ← dpre_eq_pre hport hS' hv' _ (by omega), h, hcard]

theorem enc_mem {G : SimpleGraph V} [DecidableRel G.Adj] {port : V → Fin D → V}
    {S : Finset V} {v : V} (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u)
    (hS : IsConnSet G S) (hv : v ∈ S) :
    enc port G v S ∈ powersetCard (S.card - 1) (range ((S.card - 1) * D)) := by
  refine mem_powersetCard.2 ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
    have hk' := mem_range.1 hk
    exact mem_range.2 (lt_of_lt_of_le (cs_lt hport hS hv (by omega))
      (Nat.mul_le_mul_right _ (by omega)))
  · rw [enc, card_image_of_injOn, card_range]
    intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (cs_strictMono hport hS hv i j h (mem_range.1 hj)).ne hij
    · exact (cs_strictMono hport hS hv j i h (mem_range.1 hi)).ne hij.symm

end Decode

end Explore

def connSets {V : Type*} (G : SimpleGraph V) (v : V) (n : ℕ) : Set (Finset V) :=
  {S | v ∈ S ∧ S.card = n ∧ IsConnSet G S}

open Classical in
theorem exists_port {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ x, G.degree x ≤ D) :
    ∃ port : V → Fin D → V, ∀ x u, G.Adj x u → ∃ i, port x i = u := by
  refine ⟨fun x i => ((G.neighborFinset x).toList).getD i x, fun x u hxu => ?_⟩
  have hu : u ∈ (G.neighborFinset x).toList :=
    mem_toList.2 ((G.mem_neighborFinset x u).2 hxu)
  have hidx := List.idxOf_lt_length_iff.2 hu
  have hD : (G.neighborFinset x).toList.length ≤ D := by
    rw [length_toList, G.card_neighborFinset_eq_degree x]; exact hdeg x
  refine ⟨⟨_, lt_of_lt_of_le hidx hD⟩, ?_⟩
  simp only
  rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]

open Classical in
theorem connSets_finite {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D : ℕ}
    {port : V → Fin D → V} (hport : ∀ x u, G.Adj x u → ∃ i, port x i = u) (v : V) (n : ℕ) :
    (connSets G v n).Finite :=
  Set.Finite.of_finite_image (f := Explore.enc port G v)
    ((powersetCard (n - 1) (range ((n - 1) * D))).finite_toSet.subset
      (Set.image_subset_iff.2 fun S hS => Set.mem_preimage.2 (by
        rcases hS with ⟨hv, hn, hc⟩
        rw [← hn]
        exact Explore.enc_mem hport hc hv)))
    (fun S hS S' hS' h =>
      Explore.eq_of_enc_eq hport hS.2.2 hS.1 hS'.2.2 hS'.1 (hS.2.1.trans hS'.2.1.symm) h)

open Classical in
/-- Unconditional lattice-animal count: in a locally finite simple graph of maximal degree at most
`D`, the number of connected vertex sets of size `n` containing `v` is at most `(e * D) ^ (n - 1)`. -/
theorem animal_count_le {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ x, G.degree x ≤ D) (v : V) (n : ℕ) :
    ((connSets G v n).ncard : ℝ) ≤ (Real.exp 1 * D) ^ (n - 1) := by
  obtain ⟨port, hport⟩ := exists_port G hdeg
  have hnc : (connSets G v n).ncard ≤ ((n - 1) * D).choose (n - 1) := by
    calc (connSets G v n).ncard
        ≤ ((powersetCard (n - 1) (range ((n - 1) * D)) : Finset (Finset ℕ)) :
            Set (Finset ℕ)).ncard :=
          Set.ncard_le_ncard_of_injOn (Explore.enc port G v)
            (fun S hS => by
              rcases hS with ⟨hv, hn, hc⟩
              rw [← hn]
              exact Explore.enc_mem hport hc hv)
            (fun S hS S' hS' h =>
              Explore.eq_of_enc_eq hport hS.2.2 hS.1 hS'.2.2 hS'.1 (hS.2.1.trans hS'.2.1.symm) h)
      _ = ((n - 1) * D).choose (n - 1) := by
          rw [Set.ncard_coe_finset, card_powersetCard, card_range]
  calc ((connSets G v n).ncard : ℝ) ≤ (((n - 1) * D).choose (n - 1) : ℝ) := by
        exact_mod_cast hnc
    _ ≤ (((n - 1) * D : ℕ) : ℝ) ^ (n - 1) / (n - 1).factorial := Nat.choose_le_pow_div _ _
    _ = (D : ℝ) ^ (n - 1) * (((n - 1 : ℕ) : ℝ) ^ (n - 1) / (n - 1).factorial) := by
        push_cast; ring
    _ ≤ (D : ℝ) ^ (n - 1) * Real.exp ((n - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)
          (by positivity)
    _ = (Real.exp 1 * D) ^ (n - 1) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]

end Animals

/-! ## Part III: Theorem 1 — Root-Step Decoupled Peierls Generating Function (`m = 6 → 3`) -/

section PeierlsDecoupled

variable {β : Type*} [DecidableEq β]

open Classical in
theorem sum_connSets_pow_le (G : SimpleGraph β) [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ x, G.degree x ≤ D) (U : Finset β) (v : β) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : Real.exp 1 * D * x < 1) :
    ∑ P ∈ U.powerset.filter (fun P => v ∈ P ∧ IsConnSet G P), x ^ P.card ≤
      x / (1 - Real.exp 1 * D * x) := by
  set 𝒜 := U.powerset.filter (fun P => v ∈ P ∧ IsConnSet G P) with h𝒜
  set r := Real.exp 1 * D * x with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨port, hport⟩ := exists_port G hdeg
  have hcount : ∀ n, ((𝒜.filter fun P => P.card = n).card : ℝ) ≤ (Real.exp 1 * D) ^ (n - 1) := by
    intro n
    have hsub : ((𝒜.filter fun P => P.card = n : Finset (Finset β)) : Set (Finset β)) ⊆
        connSets G v n := by
      intro P hP
      simp only [h𝒜, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_powerset] at hP
      exact ⟨hP.1.2.1, hP.2, hP.1.2.2⟩
    have h := Set.ncard_le_ncard hsub (connSets_finite hport v n)
    rw [Set.ncard_coe_finset] at h
    exact (Nat.cast_le.2 h).trans (animal_count_le G hdeg v n)
  have hfib : ∑ P ∈ 𝒜, x ^ P.card =
      ∑ n ∈ range (U.card + 1), ((𝒜.filter fun P => P.card = n).card : ℝ) * x ^ n := by
    rw [← sum_fiberwise_of_maps_to (s := 𝒜) (t := range (U.card + 1)) (g := Finset.card)
      (fun P hP => mem_range.2 (Nat.lt_succ_of_le (card_le_card (mem_powerset.1
        (mem_filter.1 hP).1))))]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2], sum_const, nsmul_eq_mul]
  have h0 : (𝒜.filter fun P => P.card = 0) = ∅ := by
    refine filter_false_of_mem fun P hP h => ?_
    rw [card_eq_zero] at h
    subst h
    simp [h𝒜] at hP
  rw [hfib, sum_range_succ', h0, card_empty, Nat.cast_zero, zero_mul, add_zero]
  calc ∑ n ∈ range U.card, ((𝒜.filter fun P => P.card = n + 1).card : ℝ) * x ^ (n + 1)
      ≤ ∑ n ∈ range U.card, (Real.exp 1 * D) ^ n * x ^ (n + 1) := by
        refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
        simpa using hcount (n + 1)
    _ = x * ∑ n ∈ range U.card, r ^ n := by
        rw [mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [hr, mul_pow, pow_succ]
        ring
    _ ≤ x * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ hx0
        have h1r : 0 < 1 - r := by linarith
        rw [geom_sum_eq (ne_of_lt hx), ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 U.card]) h1r.le
    _ = x / (1 - r) := by ring

open Classical in
theorem sum_conn_meets_le {ι : Type*} (G : SimpleGraph β) [G.LocallyFinite] {d : ℕ}
    (hdeg : ∀ x, G.degree x ≤ d) (U : Finset β) (I : Finset ι) (N : ι → Finset β) {V : ℝ}
    (hN : ∀ ρ ∈ I, ((N ρ).card : ℝ) ≤ V) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : Real.exp 1 * d * x < 1) :
    ∑ P ∈ U.powerset.filter (fun P => IsConnSet G P ∧ (P ∩ I.biUnion N).Nonempty),
      x ^ P.card ≤ I.card * (V * (x / (1 - Real.exp 1 * d * x))) := by
  set 𝒮 := U.powerset.filter (fun P => IsConnSet G P ∧ (P ∩ I.biUnion N).Nonempty) with h𝒮
  calc ∑ P ∈ 𝒮, x ^ P.card
      ≤ ∑ P ∈ 𝒮, ∑ ρ ∈ I, ∑ v ∈ N ρ, (if v ∈ P then x ^ P.card else 0) := by
        refine sum_le_sum fun P hP => ?_
        obtain ⟨v, hv⟩ := (mem_filter.1 hP).2.2
        obtain ⟨hvP, hvN⟩ := mem_inter.1 hv
        obtain ⟨ρ, hρ, hvρ⟩ := mem_biUnion.1 hvN
        calc x ^ P.card = if v ∈ P then x ^ P.card else 0 := by simp [hvP]
          _ ≤ ∑ v' ∈ N ρ, (if v' ∈ P then x ^ P.card else 0) :=
            single_le_sum (f := fun v' => if v' ∈ P then x ^ P.card else 0)
              (fun v' _ => by split_ifs <;> positivity) hvρ
          _ ≤ ∑ ρ' ∈ I, ∑ v' ∈ N ρ', (if v' ∈ P then x ^ P.card else 0) :=
            single_le_sum (f := fun ρ' => ∑ v' ∈ N ρ', (if v' ∈ P then x ^ P.card else 0))
              (fun ρ' _ => sum_nonneg fun v' _ => by split_ifs <;> positivity) hρ
    _ = ∑ ρ ∈ I, ∑ v ∈ N ρ, ∑ P ∈ 𝒮, (if v ∈ P then x ^ P.card else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun ρ _ => sum_comm
    _ ≤ ∑ ρ ∈ I, ∑ v ∈ N ρ, x / (1 - Real.exp 1 * d * x) := by
        refine sum_le_sum fun ρ _ => sum_le_sum fun v _ => ?_
        rw [← sum_filter]
        refine (sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => by positivity).trans
          (sum_connSets_pow_le G hdeg U v hx0 hx)
        intro P hP
        simp only [h𝒮, mem_filter] at hP
        exact mem_filter.2 ⟨hP.1.1, hP.2, hP.1.2.1⟩
    _ ≤ ∑ ρ ∈ I, V * (x / (1 - Real.exp 1 * d * x)) := by
        refine sum_le_sum fun ρ hρ => ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hN ρ hρ) (div_nonneg hx0 (by linarith))
    _ = I.card * (V * (x / (1 - Real.exp 1 * d * x))) := by
        rw [sum_const, nsmul_eq_mul]

/-- `e^{1/2} ≤ 2`, deduced from `1 - 1/2 ≤ e^{-1/2}`. -/
theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hpos := Real.exp_pos (1 / 2)
  have hmul : Real.exp (1 / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

/--Strict algebraic dominance of root-step decoupling over the product `8 e V d q`. -/
theorem epsMax_lt_epsTomar {V q : ℝ} {d : ℕ} (hV : 1 ≤ V) (hd : 1 ≤ d) (hq : 0 < q) :
    2 * max (2 * V) (Real.exp 1 * d) * q < 8 * Real.exp 1 * V * d * q := by
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine mul_lt_mul_of_pos_right ?_ hq
  rcases le_total (2 * V) (Real.exp 1 * d) with hle | hle
  · rw [max_eq_right hle]
    have h1 : (2 : ℝ) < Real.exp 1 * d := by nlinarith
    have h2 : Real.exp 1 * d * 1 ≤ Real.exp 1 * d * V :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    nlinarith
  · rw [max_eq_left hle]
    have h1 : (2 : ℝ) < Real.exp 1 * d := by nlinarith
    have h2 : 2 * V < Real.exp 1 * d * V := by nlinarith
    nlinarith

open Classical in
/-- **Theorem 1 (Root-Step Decoupled Peierls Generating-Function Bound, `m = 6 → 3`)**.
Replacing the coupled choice `x = 1 / (8 e V d)` by `x = 1 / (2 max(2V, e d))` decouples the root
neighborhood size `V` from the animal step degree `d`, proving that the parts meeting `⋃_{ρ ∈ I} N_ρ`
have total cardinality at least `u₀` with probability at most
`2^{|I|} * (2 * max (2 * V) (e * d) * q) ^ u₀`. -/
theorem peierls_parts_max {α ι : Type*} [DecidableEq α] (G : SimpleGraph β) [G.LocallyFinite]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ x, G.degree x ≤ d) {δ q V : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hq : 0 ≤ q) (hV : 1 ≤ V) (S : Finset α) (U : Finset β) (M : Finset α → Finset β)
    (hmarks : ∀ W : Finset β,
      berAvg δ S (fun Ds => if W ⊆ M Ds then (1 : ℝ) else 0) ≤ q ^ W.card)
    (partsFn : Finset α → Finset (Finset β))
    (hparts : ∀ Ds ⊆ S, ∀ P ∈ partsFn Ds, P ⊆ M Ds ∧ P ⊆ U ∧ IsConnSet G P)
    (hdisj : ∀ Ds ⊆ S, ((partsFn Ds : Finset (Finset β)) : Set (Finset β)).PairwiseDisjoint id)
    (I : Finset ι) (N : ι → Finset β) (hN : ∀ ρ ∈ I, ((N ρ).card : ℝ) ≤ V)
    (hε : 2 * max (2 * V) (Real.exp 1 * d) * q ≤ 1) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    berAvg δ S (fun Ds => if u₀ ≤ ∑ P ∈ (partsFn Ds).filter (fun P => (P ∩ I.biUnion N).Nonempty),
        (P.card : ℝ) then (1 : ℝ) else 0) ≤
      2 ^ I.card * (2 * max (2 * V) (Real.exp 1 * d) * q) ^ u₀ := by
  set Nall := I.biUnion N
  set 𝒮 := U.powerset.filter (fun P => IsConnSet G P ∧ (P ∩ Nall).Nonempty)
  set B := max (2 * V) (Real.exp 1 * d) with hBdef
  set ε := 2 * B * q with hεdef
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB_ge_2V : 2 * V ≤ B := le_max_left _ _
  have hB_ge_ed : Real.exp 1 * d ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  have hε0 : 0 ≤ ε := by positivity
  set 𝒯 := 𝒮.powerset.filter (fun F : Finset (Finset β) =>
    (↑F : Set (Finset β)).PairwiseDisjoint id ∧ u₀ ≤ ∑ P ∈ F, (P.card : ℝ))
  have hub : ∀ Ds ⊆ S, (if u₀ ≤ ∑ P ∈ (partsFn Ds).filter (fun P => (P ∩ Nall).Nonempty),
      (P.card : ℝ) then (1 : ℝ) else 0) ≤
      ∑ F ∈ 𝒯, (if F.biUnion id ⊆ M Ds then (1 : ℝ) else 0) := by
    intro Ds hDs
    split_ifs with hE
    · set F0 := (partsFn Ds).filter (fun P => (P ∩ Nall).Nonempty)
      have hF0 : F0 ∈ 𝒯 := by
        refine mem_filter.2 ⟨mem_powerset.2 fun P hP => ?_,
          (hdisj Ds hDs).subset fun P hP => mem_coe.2 (mem_filter.1 (mem_coe.1 hP)).1, hE⟩
        obtain ⟨hPp, hPN⟩ := mem_filter.1 hP
        obtain ⟨-, hPU, hPc⟩ := hparts Ds hDs P hPp
        exact mem_filter.2 ⟨mem_powerset.2 hPU, hPc, hPN⟩
      have hsub : F0.biUnion id ⊆ M Ds := by
        intro y hy
        obtain ⟨P, hP, hyP⟩ := mem_biUnion.1 hy
        exact (hparts Ds hDs P (mem_filter.1 hP).1).1 hyP
      calc (1 : ℝ) = if F0.biUnion id ⊆ M Ds then 1 else 0 := by simp [hsub]
        _ ≤ ∑ F ∈ 𝒯, (if F.biUnion id ⊆ M Ds then (1 : ℝ) else 0) :=
          single_le_sum (f := fun F => if F.biUnion id ⊆ M Ds then (1 : ℝ) else 0)
            (fun F _ => by split_ifs <;> norm_num) hF0
    · exact sum_nonneg fun F _ => by split_ifs <;> norm_num
  have hfam : ∀ F ∈ 𝒯, berAvg δ S (fun Ds => if F.biUnion id ⊆ M Ds then (1 : ℝ) else 0) ≤
      q ^ (∑ P ∈ F, P.card) := by
    intro F hF
    have h := hmarks (F.biUnion id)
    rwa [card_biUnion (mem_filter.1 hF).2.1] at h
  have hstep : berAvg δ S (fun Ds => if u₀ ≤ ∑ P ∈ (partsFn Ds).filter
      (fun P => (P ∩ Nall).Nonempty), (P.card : ℝ) then (1 : ℝ) else 0) ≤
      ∑ F ∈ 𝒯, q ^ (∑ P ∈ F, P.card) :=
    (berAvg_le_sum h0 h1 𝒯 _ hub).trans (sum_le_sum hfam)
  refine hstep.trans ?_
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [← hq0]
    refine (sum_nonpos fun F hF => ?_).trans (by positivity)
    have hpos : 0 < ∑ P ∈ F, P.card := by
      have h' : (0 : ℝ) < ∑ P ∈ F, (P.card : ℝ) := lt_of_lt_of_le hu₀ (mem_filter.1 hF).2.2
      exact_mod_cast h'
    rw [zero_pow hpos.ne']
  have hεpos : 0 < ε := by positivity
  set x := q / ε with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hqx : q = ε * x := by rw [hxdef]; field_simp
  have hxval : x = 1 / (2 * B) := by rw [hxdef, hεdef]; field_simp
  have hterm : ∀ F ∈ 𝒯, q ^ (∑ P ∈ F, P.card) ≤ ε ^ u₀ * x ^ (∑ P ∈ F, P.card) := by
    intro F hF
    set n := ∑ P ∈ F, P.card
    have hn : u₀ ≤ (n : ℝ) := by simpa [n] using (mem_filter.1 hF).2.2
    rw [hqx, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hεpos hε hn
  have hprod : ∑ F ∈ 𝒯, x ^ (∑ P ∈ F, P.card) ≤ ∏ P ∈ 𝒮, (1 + x ^ P.card) := by
    rw [prod_one_add]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun F _ _ => by positivity).trans
      (le_of_eq (sum_congr rfl fun F _ => ?_))
    rw [prod_pow_eq_pow_sum]
  have hexp : ∏ P ∈ 𝒮, (1 + x ^ P.card) ≤ Real.exp (∑ P ∈ 𝒮, x ^ P.card) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun P _ => by positivity) fun P _ => by
      linarith [Real.add_one_le_exp (x ^ P.card)]
  have hedx_le : Real.exp 1 * d * x ≤ 1 / 2 := by
    rw [hxval]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hedx : Real.exp 1 * d * x < 1 := by linarith
  have hroots : ∑ P ∈ 𝒮, x ^ P.card ≤ I.card * (V * (x / (1 - Real.exp 1 * d * x))) :=
    sum_conn_meets_le G hdeg U I N hN hx0 hedx
  have hVx_le : V * x ≤ 1 / 4 := by
    rw [hxval, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hper : V * (x / (1 - Real.exp 1 * d * x)) ≤ 1 / 2 := by
    have h12 : (1 : ℝ) / 2 ≤ 1 - Real.exp 1 * d * x := by linarith
    calc V * (x / (1 - Real.exp 1 * d * x)) = (V * x) / (1 - Real.exp 1 * d * x) := by ring
      _ ≤ (1 / 4) / (1 / 2) :=
          div_le_div₀ (by norm_num) hVx_le (by norm_num) h12
      _ = 1 / 2 := by norm_num
  have hfinal : Real.exp (∑ P ∈ 𝒮, x ^ P.card) ≤ 2 ^ I.card := by
    calc Real.exp (∑ P ∈ 𝒮, x ^ P.card) ≤ Real.exp (I.card * (1 / 2)) :=
          Real.exp_le_exp.2 (hroots.trans (mul_le_mul_of_nonneg_left hper (Nat.cast_nonneg _)))
      _ = Real.exp (1 / 2) ^ I.card := Real.exp_nat_mul _ _
      _ ≤ 2 ^ I.card := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two _
  calc ∑ F ∈ 𝒯, q ^ (∑ P ∈ F, P.card) ≤ ∑ F ∈ 𝒯, ε ^ u₀ * x ^ (∑ P ∈ F, P.card) :=
        sum_le_sum hterm
    _ = ε ^ u₀ * ∑ F ∈ 𝒯, x ^ (∑ P ∈ F, P.card) := by rw [mul_sum]
    _ ≤ ε ^ u₀ * Real.exp (∑ P ∈ 𝒮, x ^ P.card) :=
        mul_le_mul_of_nonneg_left (hprod.trans hexp) (Real.rpow_nonneg hε0 _)
    _ ≤ ε ^ u₀ * 2 ^ I.card := mul_le_mul_of_nonneg_left hfinal (Real.rpow_nonneg hε0 _)
    _ = 2 ^ I.card * ε ^ u₀ := mul_comm _ _

end PeierlsDecoupled

/-! ## Part IV: Theorem 2 — 3D Coarse-to-Fine Plaquette Projection (`m = 3 → 3/2`) -/

section PlaquetteProjection

/-- Lattice sites in `ℤ³` (used for both fine cube coordinates and coarse cell indices). -/
abbrev Site := Fin 3 → ℤ

/-- Oriented fine plaquettes `(x, ν)` in `ℤ³`, adjacent to unit cubes `x - e_ν` and `x`. -/
abbrev Plaq := Site × Fin 3

def unitVec (ν : Fin 3) : Site := fun k => if k = ν then 1 else 0

/-- `ℓ^∞` distance on `ℤ³`. -/
def distInf (u v : Site) : ℕ := univ.sup fun k => (u k - v k).natAbs

theorem distInf_self (u : Site) : distInf u u = 0 := by
  simp [distInf]

theorem distInf_comm (u v : Site) : distInf u v = distInf v u := by
  unfold distInf
  refine congrArg (univ.sup ·) (funext fun k => ?_)
  rw [← Int.natAbs_neg]
  congr 1
  ring

theorem distInf_le_iff {u v : Site} {r : ℕ} :
    distInf u v ≤ r ↔ ∀ k : Fin 3, (u k - v k).natAbs ≤ r := by
  simp [distInf, Finset.sup_le_iff]

/-- 1D partition of `[start, stop)` into consecutive integer intervals of positive lengths. -/
structure IntervalPartition where
  start : ℤ
  lens : List ℕ

namespace IntervalPartition

def n (P : IntervalPartition) : ℕ := P.lens.length

def pos (P : IntervalPartition) (k : ℕ) : ℤ := P.start + ((P.lens.take k).sum : ℤ)

def stop (P : IntervalPartition) : ℤ := P.pos P.n

def Pos (P : IntervalPartition) : Prop := ∀ k (hk : k < P.n), 0 < P.lens[k]

theorem pos_zero (P : IntervalPartition) : P.pos 0 = P.start := by simp [pos]

theorem pos_succ (P : IntervalPartition) {k : ℕ} (hk : k < P.n) :
    P.pos (k + 1) = P.pos k + P.lens[k] := by
  simp [pos, List.sum_take_succ _ _ hk]
  ring

theorem pos_mono (P : IntervalPartition) {k k' : ℕ} (h : k ≤ k') : P.pos k ≤ P.pos k' := by
  unfold pos
  have h1 : (P.lens.take k).sum ≤ (P.lens.take k').sum :=
    List.Sublist.sum_le_sum (List.take_sublist_take_left h) (fun _ _ => Nat.zero_le _)
  have h2 : ((P.lens.take k).sum : ℤ) ≤ ((P.lens.take k').sum : ℤ) := by exact_mod_cast h1
  linarith

theorem pos_of_le (P : IntervalPartition) {k : ℕ} (h : P.n ≤ k) : P.pos k = P.stop := by
  simp [stop, pos, List.take_of_length_le h, n]

def idx (P : IntervalPartition) (x : ℤ) : ℕ :=
  Nat.findGreatest (fun k => P.pos k ≤ x) P.n

theorem idx_le (P : IntervalPartition) (x : ℤ) : P.idx x ≤ P.n :=
  Nat.findGreatest_le _

theorem pos_idx_le (P : IntervalPartition) {x : ℤ} (hx : P.start ≤ x) :
    P.pos (P.idx x) ≤ x :=
  Nat.findGreatest_spec (P := fun k => P.pos k ≤ x) (Nat.zero_le P.n)
    (by simpa [pos_zero] using hx)

theorem lt_pos_idx_succ (P : IntervalPartition) {x : ℤ} (hx : x < P.stop) :
    x < P.pos (P.idx x + 1) := by
  by_contra h
  push Not at h
  have hle : P.idx x + 1 ≤ P.n := by
    by_contra h'
    push Not at h'
    have heq : P.idx x = P.n := le_antisymm (P.idx_le x) (by omega)
    rw [heq, P.pos_of_le (Nat.le_succ _)] at h
    omega
  have hfg := Nat.le_findGreatest (P := fun k => P.pos k ≤ x) hle h
  unfold idx at hfg
  omega

/-- Adjacent integer coordinates `x` and `x + 1` in `[start, stop)` lie in the same or adjacent
coarse intervals when all interval lengths are at least `1`. -/
theorem natAbs_idx_add_one_sub_le_one (P : IntervalPartition) (hP : P.Pos) {x : ℤ}
    (hx0 : P.start ≤ x) (hx1 : x + 1 < P.stop) :
    ((P.idx (x + 1) : ℤ) - (P.idx x : ℤ)).natAbs ≤ 1 := by
  have hle1 : P.idx x ≤ P.idx (x + 1) := by
    have hpx : P.pos (P.idx x) ≤ x + 1 := (P.pos_idx_le hx0).trans (by omega)
    exact Nat.le_findGreatest (P.idx_le x) hpx
  have hlt_x : x < P.pos (P.idx x + 1) := P.lt_pos_idx_succ (by omega)
  have hidx_lt : P.idx x < P.n := by
    by_contra hge
    push Not at hge
    have heq : P.idx x = P.n := le_antisymm (P.idx_le x) hge
    have hpx := P.pos_idx_le hx0
    rw [heq] at hpx
    unfold stop at hx1
    omega
  have hle2 : P.idx (x + 1) ≤ P.idx x + 1 := by
    by_contra hgt
    push Not at hgt
    have hk1 : P.idx x + 1 < P.n := by
      have := P.idx_le (x + 1)
      omega
    have hpos2 : P.pos (P.idx x + 1) + 1 ≤ P.pos (P.idx x + 2) := by
      rw [P.pos_succ hk1]
      have hlen_pos := hP (P.idx x + 1) hk1
      omega
    have hmono : P.pos (P.idx x + 2) ≤ P.pos (P.idx (x + 1)) := P.pos_mono hgt
    have hpx1 : P.pos (P.idx (x + 1)) ≤ x + 1 := P.pos_idx_le (by omega)
    omega
  omega

end IntervalPartition

/-- 3D coarse cubical grid partitioning a fine box into coarse cells of positive side lengths. -/
structure CoarseBox3D where
  P : Fin 3 → IntervalPartition
  hPos : ∀ k, (P k).Pos

namespace CoarseBox3D

def inCubes (G : CoarseBox3D) (c : Site) : Prop :=
  ∀ k : Fin 3, (G.P k).start ≤ c k ∧ c k < (G.P k).stop

instance (G : CoarseBox3D) (c : Site) : Decidable (G.inCubes c) :=
  inferInstanceAs (Decidable (∀ k : Fin 3, (G.P k).start ≤ c k ∧ c k < (G.P k).stop))

def cellOf (G : CoarseBox3D) (c : Site) : Site :=
  fun k => ((G.P k).idx (c k) : ℤ)

/-- Fine plaquettes in `S_all` belonging to the faces of fine cubes inside coarse site `u`. -/
def faces (G : CoarseBox3D) (S_all : Finset Plaq) (u : Site) : Finset Plaq :=
  S_all.filter fun p =>
    (G.inCubes (p.1 - unitVec p.2) ∧ G.cellOf (p.1 - unitVec p.2) = u) ∨
      (G.inCubes p.1 ∧ G.cellOf p.1 = u)

/-- **Fiber multiplicity `μ_max ≤ 2`**: every fine plaquette `p` touches at most two fine cubes
`p.1 - e_{p.2}` and `p.1`, and hence lies in `faces u` for at most two coarse sites `u`. -/
theorem card_sites_of_common_plaq_le_two (G : CoarseBox3D) (S_all : Finset Plaq)
    (p : Plaq) (W : Finset Site) (hW : ∀ u ∈ W, p ∈ G.faces S_all u) :
    W.card ≤ 2 := by
  have hsub : W ⊆ {G.cellOf (p.1 - unitVec p.2), G.cellOf p.1} := by
    intro u hu
    rcases (mem_filter.1 (hW u hu)).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
  exact (card_le_card hsub).trans (card_insert_le _ _)

/-- **Overlap coarse distance `r_ov = 1`**: any two coarse sites `u₁, u₂` sharing a fine plaquette
`p ∈ faces u₁ ∩ faces u₂` satisfy `distInf u₁ u₂ ≤ 1`. -/
theorem distInf_le_one_of_common_plaq (G : CoarseBox3D) (S_all : Finset Plaq)
    {p : Plaq} {u₁ u₂ : Site} (h1 : p ∈ G.faces S_all u₁) (h2 : p ∈ G.faces S_all u₂) :
    distInf u₁ u₂ ≤ 1 := by
  have hpair : ∀ {c₁ c₂ : Site}, c₁ = p.1 - unitVec p.2 → c₂ = p.1 →
      G.inCubes c₁ → G.inCubes c₂ → distInf (G.cellOf c₁) (G.cellOf c₂) ≤ 1 := by
    intro c₁ c₂ hc₁ hc₂ hin1 hin2
    rw [distInf_le_iff]
    intro k
    by_cases hk : k = p.2
    · rw [hk]
      have hcoord : c₂ p.2 = c₁ p.2 + 1 := by
        rw [hc₁, hc₂]
        simp [unitVec]
      have h1k := (hin1 p.2).1
      have h2k := (hin2 p.2).2
      rw [hcoord] at h2k
      simp only [cellOf]
      rw [hcoord]
      have h := (G.P p.2).natAbs_idx_add_one_sub_le_one (G.hPos p.2) h1k h2k
      rw [← Int.natAbs_neg] at h
      have heq : -(((G.P p.2).idx (c₁ p.2 + 1) : ℤ) - ((G.P p.2).idx (c₁ p.2) : ℤ)) =
          ((G.P p.2).idx (c₁ p.2) : ℤ) - ((G.P p.2).idx (c₁ p.2 + 1) : ℤ) := by ring
      rwa [heq] at h
    · have hcoord : c₁ k = c₂ k := by
        rw [hc₁, hc₂]
        simp [unitVec, hk]
      simp [cellOf, hcoord]
  rcases (mem_filter.1 h1).2 with ⟨hin1, rfl⟩ | ⟨hin1, rfl⟩ <;>
    rcases (mem_filter.1 h2).2 with ⟨hin2, rfl⟩ | ⟨hin2, rfl⟩
  · simp [distInf_self]
  · exact hpair rfl rfl hin1 hin2
  · rw [distInf_comm]
    exact hpair rfl rfl hin2 hin1
  · simp [distInf_self]

end CoarseBox3D

/-- `ℓ^∞` ball of radius `r` around `u : Site` in `ℤ³`. -/
def ballInf (u : Site) (r : ℕ) : Finset Site :=
  Fintype.piFinset fun k : Fin 3 => Finset.Icc (u k - (r : ℤ)) (u k + (r : ℤ))

theorem mem_ballInf {u v : Site} {r : ℕ} : v ∈ ballInf u r ↔ distInf u v ≤ r := by
  rw [ballInf, Fintype.mem_piFinset, distInf_le_iff]
  refine forall_congr' fun k => ?_
  rw [Finset.mem_Icc]
  omega

theorem card_ballInf (u : Site) (r : ℕ) : (ballInf u r).card = (2 * r + 1) ^ 3 := by
  rw [ballInf, Fintype.card_piFinset]
  simp only [Int.card_Icc, Fin.prod_univ_three]
  have h0 : (u 0 + (r : ℤ) + 1 - (u 0 - (r : ℤ))).toNat = 2 * r + 1 := by omega
  have h1 : (u 1 + (r : ℤ) + 1 - (u 1 - (r : ℤ))).toNat = 2 * r + 1 := by omega
  have h2 : (u 2 + (r : ℤ) + 1 - (u 2 - (r : ℤ))).toNat = 2 * r + 1 := by omega
  rw [h0, h1, h2]
  ring

/-- The `r`-adjacency graph on coarse sites in `ℤ³`. -/
def rGraph (r : ℕ) : SimpleGraph Site where
  Adj x y := x ≠ y ∧ distInf x y ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [distInf_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (r : ℕ) : DecidableRel (rGraph r).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ distInf x y ≤ r))

instance (r : ℕ) : (rGraph r).LocallyFinite := fun x =>
  Fintype.ofFinset ((ballInf x r).erase x) fun y => by
    simp only [mem_erase, mem_ballInf, SimpleGraph.mem_neighborSet, rGraph]
    exact ⟨fun h => ⟨Ne.symm h.1, h.2⟩, fun h => ⟨Ne.symm h.1, h.2⟩⟩

theorem rGraph_degree_le (r : ℕ) (x : Site) : (rGraph r).degree x ≤ (2 * r + 1) ^ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (rGraph r).neighborFinset x ⊆ ballInf x r := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    exact mem_ballInf.2 hy.2
  exact (card_le_card hsub).trans (le_of_eq (card_ballInf x r))

/-- Reflexive-transitive `r`-linkage inside a finite set `M` of marked coarse sites. -/
def Linked (M : Finset Site) (r : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v => u ∈ M ∧ v ∈ M ∧ distInf u v ≤ r

theorem linked_symm {M : Finset Site} {r : ℕ} {x y : Site} (h : Linked M r x y) :
    Linked M r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, by rw [distInf_comm]; exact hbc.2.2⟩) ih

open Classical in
/-- Partition `𝒫` of marked coarse sites `M` into `r`-connected components. -/
noncomputable def parts (M : Finset Site) (r : ℕ) : Finset (Finset Site) :=
  M.image fun m => M.filter (Linked M r m)

open Classical in
theorem parts_nonempty_and_subset {M : Finset Site} {r : ℕ} {P : Finset Site}
    (hP : P ∈ parts M r) : P.Nonempty ∧ P ⊆ M := by
  obtain ⟨m, hm, rfl⟩ := mem_image.1 hP
  exact ⟨⟨m, mem_filter.2 ⟨hm, Relation.ReflTransGen.refl⟩⟩, filter_subset _ _⟩

open Classical in
theorem parts_isClosed {M : Finset Site} {r : ℕ} {P : Finset Site} (hP : P ∈ parts M r)
    {u v : Site} (hu : u ∈ P) (hv : v ∈ M) (hd : distInf u v ≤ r) : v ∈ P := by
  obtain ⟨m, _, rfl⟩ := mem_image.1 hP
  obtain ⟨huM, hmu⟩ := mem_filter.1 hu
  exact mem_filter.2 ⟨hv, Relation.ReflTransGen.tail hmu ⟨huM, hv, hd⟩⟩

open Classical in
theorem parts_pairwiseDisjoint (M : Finset Site) (r : ℕ) :
    ((parts M r : Finset (Finset Site)) : Set (Finset Site)).PairwiseDisjoint id := by
  intro P₁ hP₁ P₂ hP₂ hne
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  apply hne
  obtain ⟨m₁, _, rfl⟩ := mem_image.1 (mem_coe.1 hP₁)
  obtain ⟨m₂, _, rfl⟩ := mem_image.1 (mem_coe.1 hP₂)
  obtain ⟨_, hm₁x⟩ := mem_filter.1 hx₁
  obtain ⟨_, hm₂x⟩ := mem_filter.1 hx₂
  ext y
  simp only [mem_filter]
  refine ⟨fun ⟨hy, hm₁y⟩ => ⟨hy, Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hm₂x
    (linked_symm hm₁x)) hm₁y⟩,
    fun ⟨hy, hm₂y⟩ => ⟨hy, Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hm₁x
    (linked_symm hm₂x)) hm₂y⟩⟩

open Classical in
theorem joinedIn_of_linked {M : Finset Site} {r : ℕ} {m : Site} :
    ∀ {u v : Site}, Linked M r u v → Linked M r m u →
      JoinedIn (rGraph r) (M.filter (Linked M r m)) u v := by
  intro u v huv hmu
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
    have hmb : Linked M r m b := Relation.ReflTransGen.trans hmu hab
    have hmc : Linked M r m c := Relation.ReflTransGen.tail hmb hbc
    by_cases heq : b = c
    · subst heq; exact ih
    · exact Relation.ReflTransGen.tail ih
        ⟨⟨heq, hbc.2.2⟩, mem_filter.2 ⟨hbc.1, hmb⟩, mem_filter.2 ⟨hbc.2.1, hmc⟩⟩

theorem joinedIn_symm {V : Type*} {G : SimpleGraph V} {Y : Finset V} {x y : V}
    (h : JoinedIn G Y x y) : JoinedIn G Y y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact Relation.ReflTransGen.trans
      (Relation.ReflTransGen.single ⟨hbc.1.symm, hbc.2.2, hbc.2.1⟩) ih

open Classical in
theorem parts_isConnSet {M : Finset Site} {r : ℕ} {P : Finset Site} (hP : P ∈ parts M r) :
    IsConnSet (rGraph r) P := by
  obtain ⟨m, _, rfl⟩ := mem_image.1 hP
  intro x hx y hy
  obtain ⟨_, hmx⟩ := mem_filter.1 hx
  obtain ⟨_, hmy⟩ := mem_filter.1 hy
  have jx := joinedIn_of_linked hmx Relation.ReflTransGen.refl
  have jy := joinedIn_of_linked hmy Relation.ReflTransGen.refl
  exact Relation.ReflTransGen.trans (joinedIn_symm jx) jy

/-- Marked coarse sites in `U_sites`: those whose fine cubes carry at least one plaquette of `D`. -/
def marks (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (D : Finset Plaq) : Finset Site :=
  U_sites.filter fun u => (G.faces S_all u ∩ D).Nonempty

/-- Induced `r`-step graph on fine plaquettes in `S_all` touching coarse sites in `U_sites`. -/
def plaqGraph (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (r : ℕ) : SimpleGraph Plaq where
  Adj p₁ p₂ := p₁ ≠ p₂ ∧ ∃ u₁ ∈ U_sites, ∃ u₂ ∈ U_sites,
    p₁ ∈ G.faces S_all u₁ ∧ p₂ ∈ G.faces S_all u₂ ∧ distInf u₁ u₂ ≤ r
  symm := ⟨fun _ _ ⟨hne, u₁, hu₁, u₂, hu₂, hp₁, hp₂, hd⟩ =>
    ⟨hne.symm, u₂, hu₂, u₁, hu₁, hp₂, hp₁, by rw [distInf_comm]; exact hd⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
noncomputable instance (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site) (r : ℕ) :
    DecidableRel (plaqGraph G S_all U_sites r).Adj :=
  Classical.decRel _

open Classical in
noncomputable def plaqNbhdFinset (G : CoarseBox3D) (S_all : Finset Plaq)
    (U_sites : Finset Site) (r : ℕ) (p₁ : Plaq) : Finset Plaq :=
  (((U_sites.filter fun u₁ => p₁ ∈ G.faces S_all u₁).biUnion fun u₁ =>
    (ballInf u₁ r ∩ U_sites).biUnion fun u₂ => G.faces S_all u₂)).erase p₁

open Classical in
noncomputable instance (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site) (r : ℕ) :
    (plaqGraph G S_all U_sites r).LocallyFinite := fun p₁ =>
  Fintype.ofFinset (plaqNbhdFinset G S_all U_sites r p₁) fun p₂ => by
    simp only [plaqNbhdFinset, mem_erase, mem_biUnion, mem_filter, mem_inter, mem_ballInf,
      SimpleGraph.mem_neighborSet, plaqGraph]
    constructor
    · rintro ⟨hne, u₁, ⟨hu₁, hp₁⟩, u₂, ⟨hd, hu₂⟩, hp₂⟩
      exact ⟨hne.symm, u₁, hu₁, u₂, hu₂, hp₁, hp₂, hd⟩
    · rintro ⟨hne, u₁, hu₁, u₂, hu₂, hp₁, hp₂, hd⟩
      exact ⟨hne.symm, u₁, ⟨hu₁, hp₁⟩, u₂, ⟨hd, hu₂⟩, hp₂⟩

open Classical in
/-- The fine-plaquette `r`-graph has degree at most `2 * F_max * (2 * r + 1) ^ 3`, where `F_max`
bounds `|faces u|` (in 3D at coarse ratio `r̄₀`, `F_max = 3 (r̄₀ + 1)^3`, equal to `24` at `r₀ = 1`). -/
theorem plaqGraph_degree_le (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (r : ℕ) {F_max : ℕ} (hF : ∀ u ∈ U_sites, (G.faces S_all u).card ≤ F_max) (p₁ : Plaq) :
    (plaqGraph G S_all U_sites r).degree p₁ ≤ 2 * F_max * (2 * r + 1) ^ 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (plaqGraph G S_all U_sites r).neighborFinset p₁ ⊆
      (U_sites.filter fun u₁ => p₁ ∈ G.faces S_all u₁).biUnion fun u₁ =>
        (ballInf u₁ r ∩ U_sites).biUnion fun u₂ => G.faces S_all u₂ := by
    intro p₂ hp₂
    rw [SimpleGraph.mem_neighborFinset] at hp₂
    obtain ⟨_, u₁, hu₁, u₂, hu₂, hp₁, hp₂', hd⟩ := hp₂
    exact mem_biUnion.2 ⟨u₁, mem_filter.2 ⟨hu₁, hp₁⟩,
      mem_biUnion.2 ⟨u₂, mem_inter.2 ⟨mem_ballInf.2 hd, hu₂⟩, hp₂'⟩⟩
  have howners : (U_sites.filter fun u₁ => p₁ ∈ G.faces S_all u₁).card ≤ 2 :=
    G.card_sites_of_common_plaq_le_two S_all p₁ _ fun u hu => (mem_filter.1 hu).2
  have hinner : ∀ u₁ ∈ U_sites.filter (fun u₁ => p₁ ∈ G.faces S_all u₁),
      ((ballInf u₁ r ∩ U_sites).biUnion fun u₂ => G.faces S_all u₂).card ≤
        (2 * r + 1) ^ 3 * F_max := by
    intro u₁ _
    calc ((ballInf u₁ r ∩ U_sites).biUnion fun u₂ => G.faces S_all u₂).card
        ≤ ∑ u₂ ∈ ballInf u₁ r ∩ U_sites, (G.faces S_all u₂).card := card_biUnion_le
      _ ≤ ∑ _u₂ ∈ ballInf u₁ r ∩ U_sites, F_max :=
          sum_le_sum fun u₂ hu₂ => hF u₂ (mem_inter.1 hu₂).2
      _ = (ballInf u₁ r ∩ U_sites).card * F_max := by rw [sum_const, smul_eq_mul]
      _ ≤ (ballInf u₁ r).card * F_max :=
          Nat.mul_le_mul_right _ (card_le_card inter_subset_left)
      _ = (2 * r + 1) ^ 3 * F_max := by rw [card_ballInf]
  calc ((plaqGraph G S_all U_sites r).neighborFinset p₁).card
      ≤ ((U_sites.filter fun u₁ => p₁ ∈ G.faces S_all u₁).biUnion fun u₁ =>
          (ballInf u₁ r ∩ U_sites).biUnion fun u₂ => G.faces S_all u₂).card :=
        card_le_card hsub
    _ ≤ ∑ u₁ ∈ U_sites.filter (fun u₁ => p₁ ∈ G.faces S_all u₁),
          ((ballInf u₁ r ∩ U_sites).biUnion fun u₂ => G.faces S_all u₂).card :=
        card_biUnion_le
    _ ≤ ∑ _u₁ ∈ U_sites.filter (fun u₁ => p₁ ∈ G.faces S_all u₁),
          ((2 * r + 1) ^ 3 * F_max) := sum_le_sum hinner
    _ = (U_sites.filter fun u₁ => p₁ ∈ G.faces S_all u₁).card * ((2 * r + 1) ^ 3 * F_max) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ 2 * ((2 * r + 1) ^ 3 * F_max) := Nat.mul_le_mul_right _ howners
    _ = 2 * F_max * (2 * r + 1) ^ 3 := by ring

open Classical in
/-- Witness fine plaquette `π_D(u) ∈ faces(u) ∩ D` chosen for each marked coarse site `u`. -/
noncomputable def witnessPlaq (G : CoarseBox3D) (S_all : Finset Plaq) (D : Finset Plaq)
    (u : Site) : Plaq :=
  if h : (G.faces S_all u ∩ D).Nonempty then h.choose else ((fun _ => 0), 0)

open Classical in
theorem witnessPlaq_mem (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (D : Finset Plaq) {u : Site} (hu : u ∈ marks G S_all U_sites D) :
    witnessPlaq G S_all D u ∈ G.faces S_all u ∧ witnessPlaq G S_all D u ∈ D ∧ u ∈ U_sites := by
  obtain ⟨huU, hne⟩ := mem_filter.1 hu
  have hmem : witnessPlaq G S_all D u ∈ G.faces S_all u ∩ D := by
    simp only [witnessPlaq, hne, ↓reduceDIte]
    exact hne.choose_spec
  exact ⟨(mem_inter.1 hmem).1, (mem_inter.1 hmem).2, huU⟩

open Classical in
/-- Projection `F_P = P.image (witnessPlaq D)` of a coarse part `P` onto its witness plaquettes. -/
noncomputable def projPart (G : CoarseBox3D) (S_all : Finset Plaq) (D : Finset Plaq)
    (P : Finset Site) : Finset Plaq :=
  P.image (witnessPlaq G S_all D)

open Classical in
/-- **Cardinality bound `|P| ≤ 2 |F_P|`**: follows from fiber multiplicity `μ_max ≤ 2`. -/
theorem card_part_le_two_mul_projPart (G : CoarseBox3D) (S_all : Finset Plaq)
    (U_sites : Finset Site) (D : Finset Plaq) {P : Finset Site}
    (hPM : P ⊆ marks G S_all U_sites D) :
    P.card ≤ 2 * (projPart G S_all D P).card := by
  unfold projPart
  refine card_le_mul_card_image P 2 fun p hp => ?_
  refine G.card_sites_of_common_plaq_le_two S_all p _ fun u hu => ?_
  obtain ⟨huP, rfl⟩ := mem_filter.1 hu
  exact (witnessPlaq_mem G S_all U_sites D (hPM huP)).1

open Classical in
/-- **Pairwise disjointness across `r'`-components (`1 ≤ r'`)**: because `r_ov = 1 ≤ r'` and
`r'`-components are closed under `distInf ≤ r'`, no witness plaquette can belong to projections of
two distinct `r'`-components. -/
theorem projPart_disjoint_of_ne (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (D : Finset Plaq) {rp : ℕ} (hrp : 1 ≤ rp) {P₁ P₂ : Finset Site}
    (hP₁ : P₁ ∈ parts (marks G S_all U_sites D) rp)
    (hP₂ : P₂ ∈ parts (marks G S_all U_sites D) rp) (hne : P₁ ≠ P₂) :
    Disjoint (projPart G S_all D P₁) (projPart G S_all D P₂) := by
  rw [disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨u₁, hu₁, rfl⟩ := mem_image.1 hp₁
  obtain ⟨u₂, hu₂, heq⟩ := mem_image.1 hp₂
  have hM₁ := (parts_nonempty_and_subset hP₁).2 hu₁
  have hM₂ := (parts_nonempty_and_subset hP₂).2 hu₂
  have hw₁ := (witnessPlaq_mem G S_all U_sites D hM₁).1
  have hw₂ := (witnessPlaq_mem G S_all U_sites D hM₂).1
  rw [← heq] at hw₁
  have hd : distInf u₁ u₂ ≤ rp :=
    (G.distInf_le_one_of_common_plaq S_all hw₁ hw₂).trans hrp
  have hu₂_in_P₁ : u₂ ∈ P₁ := parts_isClosed hP₁ hu₁ hM₂ hd
  have hdisj := parts_pairwiseDisjoint (marks G S_all U_sites D) rp hP₁ hP₂ hne
  exact disjoint_left.1 hdisj hu₂_in_P₁ hu₂

open Classical in
theorem projPart_injOn (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (D : Finset Plaq) {rp : ℕ} (hrp : 1 ≤ rp) :
    Set.InjOn (projPart G S_all D)
      ((parts (marks G S_all U_sites D) rp : Finset (Finset Site)) : Set (Finset Site)) := by
  intro P₁ hP₁ P₂ hP₂ heq
  by_contra hne
  have hdisj := projPart_disjoint_of_ne G S_all U_sites D hrp (mem_coe.1 hP₁) (mem_coe.1 hP₂) hne
  rw [heq] at hdisj
  obtain ⟨u, hu⟩ := (parts_nonempty_and_subset (mem_coe.1 hP₂)).1
  have hw : witnessPlaq G S_all D u ∈ projPart G S_all D P₂ := mem_image_of_mem _ hu
  exact disjoint_left.1 hdisj hw hw

open Classical in
theorem projPart_isConnSet (G : CoarseBox3D) (S_all : Finset Plaq) (U_sites : Finset Site)
    (D : Finset Plaq) {rp : ℕ} {P : Finset Site}
    (hP : P ∈ parts (marks G S_all U_sites D) rp) :
    IsConnSet (plaqGraph G S_all U_sites rp) (projPart G S_all D P) := by
  have hPM := (parts_nonempty_and_subset hP).2
  have hconn := parts_isConnSet hP
  intro p₁ hp₁ p₂ hp₂
  obtain ⟨u₁, hu₁, rfl⟩ := mem_image.1 hp₁
  obtain ⟨u₂, hu₂, rfl⟩ := mem_image.1 hp₂
  have hj := hconn u₁ hu₁ u₂ hu₂
  clear hp₁ hp₂ hu₁ hu₂
  induction hj with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨⟨_, hd⟩, hbP, hcP⟩ := hbc
    by_cases heq : witnessPlaq G S_all D b = witnessPlaq G S_all D c
    · rw [← heq]; exact ih
    · obtain ⟨hfb, _, hbU⟩ := witnessPlaq_mem G S_all U_sites D (hPM hbP)
      obtain ⟨hfc, _, hcU⟩ := witnessPlaq_mem G S_all U_sites D (hPM hcP)
      exact Relation.ReflTransGen.tail ih
        ⟨⟨heq, b, hbU, c, hcU, hfb, hfc, hd⟩,
          mem_image_of_mem _ hbP, mem_image_of_mem _ hcP⟩

open Classical in
/-- **Theorem 2 (Direct Fine-Plaquette Witness Peierls Bound, `m = 3 → 3/2`)**.
Projecting each `r'`-component `P ∈ parts (marks D) rp` (`1 ≤ rp`) to its witness fine-plaquette
set `F_P ⊆ D` (`|P| ≤ 2 |F_P|`, `F_P ∩ F_{P'} = ∅`) and applying Theorem 1 directly to `{F_P}` on
`plaqGraph` with exact Bernoulli rate `q = δ` at threshold `u₀ / 2` yields the drop-in Peierls rate
`ε_sharp = √(4 F_max max(V, e (2 rp + 1)^3)) · √δ`, halving the spatial Debye exponent from
`3 π² v_Cb(0)` to `(3/2) π² v_Cb(0)`. -/
theorem peierls_parts_plaquette {ι : Type*} (G : CoarseBox3D) (S_all : Finset Plaq)
    (U_sites : Finset Site) {rp F_max : ℕ} (hrp : 1 ≤ rp) (hF1 : 1 ≤ F_max)
    (hF : ∀ u ∈ U_sites, (G.faces S_all u).card ≤ F_max) {δ V : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (hV : 1 ≤ V) (I : Finset ι) (N : ι → Finset Site)
    (hN : ∀ ρ ∈ I, ((N ρ).card : ℝ) ≤ V)
    (hε : Real.sqrt (4 * (F_max : ℝ) * max V (Real.exp 1 * ((2 * rp + 1) ^ 3 : ℕ))) *
      Real.sqrt δ ≤ 1)
    {u₀ : ℝ} (hu₀ : 0 < u₀) :
    berAvg δ S_all (fun D => if u₀ ≤ ∑ P ∈ (parts (marks G S_all U_sites D) rp).filter
        (fun P => (P ∩ I.biUnion N).Nonempty), (P.card : ℝ) then (1 : ℝ) else 0) ≤
      2 ^ I.card *
        (Real.sqrt (4 * (F_max : ℝ) * max V (Real.exp 1 * ((2 * rp + 1) ^ 3 : ℕ))) *
          Real.sqrt δ) ^ u₀ := by
  set A_base : ℝ := 4 * (F_max : ℝ) * max V (Real.exp 1 * ((2 * rp + 1) ^ 3 : ℕ)) with hAdef
  set ε_sh : ℝ := Real.sqrt A_base * Real.sqrt δ with hεsh
  have hF1' : (1 : ℝ) ≤ F_max := by exact_mod_cast hF1
  have hmax_pos : 0 < max V (Real.exp 1 * ((2 * rp + 1) ^ 3 : ℕ)) :=
    lt_of_lt_of_le zero_lt_one (hV.trans (le_max_left _ _))
  have hApos : 0 < A_base := by positivity
  rcases h0.eq_or_lt with hδ0 | hδpos
  · -- Case `δ = 0`: only `D = ∅` has nonzero weight, where `marks ∅ = ∅` and sum is `0 < u₀`.
    rw [← hδ0]
    have hzero : berAvg 0 S_all (fun D => if u₀ ≤ ∑ P ∈ (parts (marks G S_all U_sites D) rp).filter
        (fun P => (P ∩ I.biUnion N).Nonempty), (P.card : ℝ) then (1 : ℝ) else 0) = 0 := by
      unfold berAvg
      refine sum_eq_zero fun D hD => ?_
      by_cases hDe : D = ∅
      · subst hDe
        have hm0 : marks G S_all U_sites ∅ = ∅ := by
          ext u; simp [marks]
        simp [hm0, parts, not_le.2 hu₀]
      · have hc : 0 < D.card := card_pos.2 (nonempty_iff_ne_empty.2 hDe)
        rw [zero_pow hc.ne', zero_mul, zero_mul]
    rw [hzero]
    positivity
  -- Case `δ > 0`: project parts to `plaqGraph` and apply `peierls_parts_max` at `u₀ / 2`.
  let N_pl : ι → Finset Plaq := fun ρ => (N ρ ∩ U_sites).biUnion (G.faces S_all)
  let parts_pl : Finset Plaq → Finset (Finset Plaq) := fun D =>
    (parts (marks G S_all U_sites D) rp).image (projPart G S_all D)
  have hd_pl : 1 ≤ 2 * F_max * (2 * rp + 1) ^ 3 := by
    have : 1 ≤ (2 * rp + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hV_pl : (1 : ℝ) ≤ (F_max : ℝ) * V := by nlinarith
  have hN_pl : ∀ ρ ∈ I, ((N_pl ρ).card : ℝ) ≤ (F_max : ℝ) * V := by
    intro ρ hρ
    have hc : (N_pl ρ).card ≤ (N ρ).card * F_max := by
      calc (N_pl ρ).card ≤ ∑ u ∈ N ρ ∩ U_sites, (G.faces S_all u).card := card_biUnion_le
        _ ≤ ∑ _u ∈ N ρ ∩ U_sites, F_max := sum_le_sum fun u hu => hF u (mem_inter.1 hu).2
        _ = (N ρ ∩ U_sites).card * F_max := by rw [sum_const, smul_eq_mul]
        _ ≤ (N ρ).card * F_max := Nat.mul_le_mul_right _ (card_le_card inter_subset_left)
    calc ((N_pl ρ).card : ℝ) ≤ ((N ρ).card : ℝ) * F_max := by exact_mod_cast hc
      _ ≤ V * F_max := mul_le_mul_of_nonneg_right (hN ρ hρ) (by positivity)
      _ = (F_max : ℝ) * V := mul_comm _ _
  have hA_eq : 2 * max (2 * ((F_max : ℝ) * V))
      (Real.exp 1 * ((2 * F_max * (2 * rp + 1) ^ 3 : ℕ) : ℝ)) = A_base := by
    rw [hAdef]
    push_cast
    have h1' : 2 * ((F_max : ℝ) * V) = (2 * (F_max : ℝ)) * V := by ring
    have h2' : Real.exp 1 * (2 * (F_max : ℝ) * (2 * (rp : ℝ) + 1) ^ 3) =
        (2 * (F_max : ℝ)) * (Real.exp 1 * (2 * (rp : ℝ) + 1) ^ 3) := by ring
    rw [h1', h2', ← mul_max_of_nonneg _ _ (by positivity)]
    ring
  have hε_sq : (2 * max (2 * ((F_max : ℝ) * V))
      (Real.exp 1 * ((2 * F_max * (2 * rp + 1) ^ 3 : ℕ) : ℝ))) * δ = ε_sh ^ 2 := by
    rw [hA_eq, hεsh, mul_pow, Real.sq_sqrt hApos.le, Real.sq_sqrt h0]
  have hε_pl : 2 * max (2 * ((F_max : ℝ) * V))
      (Real.exp 1 * ((2 * F_max * (2 * rp + 1) ^ 3 : ℕ) : ℝ)) * δ ≤ 1 := by
    rw [hε_sq]
    have h0sh : 0 ≤ ε_sh := by positivity
    nlinarith
  have hdom : ∀ D ⊆ S_all,
      (if u₀ ≤ ∑ P ∈ (parts (marks G S_all U_sites D) rp).filter
        (fun P => (P ∩ I.biUnion N).Nonempty), (P.card : ℝ) then (1 : ℝ) else 0) ≤
      (if u₀ / 2 ≤ ∑ Fp ∈ (parts_pl D).filter (fun Fp => (Fp ∩ I.biUnion N_pl).Nonempty),
        (Fp.card : ℝ) then (1 : ℝ) else 0) := by
    intro D _
    split_ifs with hL hR
    · exact le_rfl
    · exfalso; apply hR
      set Pf := (parts (marks G S_all U_sites D) rp).filter
        (fun P => (P ∩ I.biUnion N).Nonempty)
      have hinj : Set.InjOn (projPart G S_all D) (Pf : Set (Finset Site)) :=
        (projPart_injOn G S_all U_sites D hrp).mono (coe_subset.2 (filter_subset _ _))
      have himg_sub : Pf.image (projPart G S_all D) ⊆
          (parts_pl D).filter (fun Fp => (Fp ∩ I.biUnion N_pl).Nonempty) := by
        intro Fp hFp
        obtain ⟨P, hP, rfl⟩ := mem_image.1 hFp
        obtain ⟨hPmem, u, hu⟩ := mem_filter.1 hP
        obtain ⟨huP, huN⟩ := mem_inter.1 hu
        obtain ⟨ρ, hρ, huρ⟩ := mem_biUnion.1 huN
        have hM := (parts_nonempty_and_subset hPmem).2 huP
        obtain ⟨hfu, _, huU⟩ := witnessPlaq_mem G S_all U_sites D hM
        refine mem_filter.2 ⟨mem_image_of_mem _ hPmem, witnessPlaq G S_all D u,
          mem_inter.2 ⟨mem_image_of_mem _ huP,
            mem_biUnion.2 ⟨ρ, hρ, mem_biUnion.2 ⟨u, mem_inter.2 ⟨huρ, huU⟩, hfu⟩⟩⟩⟩
      have hsum_le : ∑ P ∈ Pf, (P.card : ℝ) ≤
          2 * ∑ Fp ∈ Pf.image (projPart G S_all D), (Fp.card : ℝ) := by
        rw [sum_image hinj, mul_sum]
        refine sum_le_sum fun P hP => ?_
        have hc := card_part_le_two_mul_projPart G S_all U_sites D
          (parts_nonempty_and_subset (mem_filter.1 hP).1).2
        exact_mod_cast hc
      have hsub_sum : ∑ Fp ∈ Pf.image (projPart G S_all D), (Fp.card : ℝ) ≤
          ∑ Fp ∈ (parts_pl D).filter (fun Fp => (Fp ∩ I.biUnion N_pl).Nonempty), (Fp.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => Nat.cast_nonneg _
      linarith
    · norm_num
    · exact le_rfl
  have hPmax := peierls_parts_max (plaqGraph G S_all U_sites rp) hd_pl
    (plaqGraph_degree_le G S_all U_sites rp hF) h0 h1 h0 hV_pl S_all S_all id
    (fun W => berAvg_subset_le h0 S_all W) parts_pl
    (fun D _ Fp hFp => by
      obtain ⟨P, hP, rfl⟩ := mem_image.1 hFp
      have hPM := (parts_nonempty_and_subset hP).2
      refine ⟨fun p hp => ?_, fun p hp => ?_, projPart_isConnSet G S_all U_sites D hP⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
        exact (witnessPlaq_mem G S_all U_sites D (hPM hu)).2.1
      · obtain ⟨u, hu, rfl⟩ := mem_image.1 hp
        exact (mem_filter.1 (witnessPlaq_mem G S_all U_sites D (hPM hu)).1).1)
    (fun D _ => by
      intro F₁ hF₁ F₂ hF₂ hne
      obtain ⟨P₁, hP₁, rfl⟩ := mem_image.1 (mem_coe.1 hF₁)
      obtain ⟨P₂, hP₂, rfl⟩ := mem_image.1 (mem_coe.1 hF₂)
      exact projPart_disjoint_of_ne G S_all U_sites D hrp hP₁ hP₂ fun h => hne (congrArg _ h))
    I N_pl hN_pl hε_pl (half_pos hu₀)
  refine (berAvg_mono h0 h1 hdom).trans (hPmax.trans (le_of_eq ?_))
  congr 1
  rw [hε_sq]
  have hεpos : 0 < ε_sh := mul_pos (Real.sqrt_pos.2 hApos) (Real.sqrt_pos.2 hδpos)
  rw [← Real.rpow_natCast ε_sh 2, ← Real.rpow_mul hεpos.le]
  push_cast
  ring_nf

end PlaquetteProjection

/-! ## Part V: Saddle-Point Bijection, Certified Threshold Enclosures, and Asymptotics -/

section SaddleAndThresholds

/-- Certified rational upper bound on `exp t` for `t = k + x` with `0 ≤ x ≤ 1`, combining
`Real.exp_bound'` with Mathlib's `exp 1 < 2.7182818286`. -/
theorem exp_le_of_taylor (t : ℝ) (k n : ℕ) (hx0 : 0 ≤ t - k) (hx1 : t - k ≤ 1) (hn : 0 < n) :
    Real.exp t ≤ 2.7182818286 ^ k * ((∑ m ∈ range n, (t - k) ^ m / m.factorial) +
      (t - k) ^ n * (n + 1) / (n.factorial * n)) := by
  have h1 : Real.exp t = Real.exp 1 ^ k * Real.exp (t - k) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [h1]
  have h2 := Real.exp_bound' hx0 hx1 hn
  have h3 : Real.exp 1 ^ k ≤ 2.7182818286 ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k
  have h4 : 0 ≤ Real.exp (t - k) := (Real.exp_pos _).le
  have h5 : (0 : ℝ) ≤ 2.7182818286 ^ k := by positivity
  calc Real.exp 1 ^ k * Real.exp (t - k) ≤ 2.7182818286 ^ k * Real.exp (t - k) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5

/-- Certified rational lower bound on `exp t` for `t = k + x` with `0 ≤ x`, combining
`Real.sum_le_exp_of_nonneg` with Mathlib's `2.7182818283 < exp 1`. -/
theorem le_exp_of_taylor (t : ℝ) (k n : ℕ) (hx0 : 0 ≤ t - k) :
    2.7182818283 ^ k * (∑ m ∈ range n, (t - k) ^ m / m.factorial) ≤ Real.exp t := by
  have h1 : Real.exp t = Real.exp 1 ^ k * Real.exp (t - k) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [h1]
  have h2 := Real.sum_le_exp_of_nonneg hx0 n
  have h3 : 2.7182818283 ^ k ≤ Real.exp 1 ^ k :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have h4 : 0 ≤ ∑ m ∈ range n, (t - k) ^ m / m.factorial :=
    sum_nonneg fun m _ => by positivity
  calc 2.7182818283 ^ k * (∑ m ∈ range n, (t - k) ^ m / m.factorial)
      ≤ Real.exp 1 ^ k * (∑ m ∈ range n, (t - k) ^ m / m.factorial) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ Real.exp 1 ^ k * Real.exp (t - k) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Saddle-point coupling parametrization `K(t) = e^t / (2 t)` for `t = log(2 a_*(K)) > 1`. -/
noncomputable def Kof (t : ℝ) : ℝ := Real.exp t / (2 * t)

/-- Leading saddle-point defect exponent `F_sp(t) = t (t - 2) / 4 + t e^{-t} = c_δ^{sp}(K)/(2K)`. -/
noncomputable def Fsp (t : ℝ) : ℝ := t * (t - 2) / 4 + t * Real.exp (-t)

/-- Corrected saddle-point defect exponent
`G_sp(t) = F_sp(t) - t / (2 e^{2t}) = (c_δ^{sp}(K) - 1/(4 a_*(K))) / (2K)`. -/
noncomputable def Gsp (t : ℝ) : ℝ := Fsp t - t / (2 * Real.exp (2 * t))

theorem hasDerivAt_Kof {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt Kof (Real.exp t * (t - 1) / (2 * t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have h : HasDerivAt (fun t => Real.exp t / (2 * t))
      ((Real.exp t * (2 * t) - Real.exp t * 2) / (2 * t) ^ 2) t :=
    (Real.hasDerivAt_exp t).div h1 (by positivity)
  refine h.congr_deriv ?_
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem hasDerivAt_Fsp (t : ℝ) :
    HasDerivAt Fsp ((t - 1) * (1 / 2 - Real.exp (-t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t * (t - 2) / 4) ((1 * (t - 2) + t * 1) / 4) t :=
    ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub_const 2)).div_const 4
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg' t).exp
  have h2 : HasDerivAt (fun t : ℝ => t * Real.exp (-t))
      (1 * Real.exp (-t) + t * (Real.exp (-t) * (-1))) t :=
    (hasDerivAt_id' t).mul h3
  exact (h1.add h2).congr_deriv (by ring)

theorem exp_neg_lt_half {t : ℝ} (ht : 1 < t) : Real.exp (-t) < 1 / 2 := by
  have : Real.exp (-t) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
  exact this.trans Real.exp_neg_one_lt_half

theorem Kof_strictMonoOn : StrictMonoOn Kof (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t ht
    exact (hasDerivAt_Kof (by simp at ht; linarith)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hasDerivAt_Kof (by linarith)).deriv]
    have : 0 < t - 1 := by linarith
    positivity

theorem Fsp_strictMonoOn : StrictMonoOn Fsp (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t _
    exact (hasDerivAt_Fsp t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hasDerivAt_Fsp t).deriv]
    have h1 : 0 < t - 1 := by linarith
    have h2 : 0 < 1 / 2 - Real.exp (-t) := by linarith [exp_neg_lt_half ht']
    positivity

theorem hasDerivAt_Gsp (t : ℝ) :
    HasDerivAt Gsp
      ((t - 1) * (1 / 2 - Real.exp (-t)) + (2 * t - 1) / (2 * Real.exp (2 * t))) t := by
  have he1 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * t) * (2 * 1)) t :=
    ((hasDerivAt_id' t).const_mul 2).exp
  have he : HasDerivAt (fun t : ℝ => 2 * Real.exp (2 * t))
      (2 * (Real.exp (2 * t) * (2 * 1))) t :=
    he1.const_mul 2
  have hq : HasDerivAt (fun t : ℝ => t / (2 * Real.exp (2 * t)))
      ((1 * (2 * Real.exp (2 * t)) - t * (2 * (Real.exp (2 * t) * (2 * 1)))) /
        (2 * Real.exp (2 * t)) ^ 2) t :=
    (hasDerivAt_id' t).div he (by positivity)
  refine ((hasDerivAt_Fsp t).sub hq).congr_deriv ?_
  have h0 : Real.exp (2 * t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

theorem Gsp_strictMonoOn : StrictMonoOn Gsp (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro t _
    exact (hasDerivAt_Gsp t).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : 1 < t := ht
    rw [(hasDerivAt_Gsp t).deriv]
    have h1 : 0 < t - 1 := by linarith
    have h2 : 0 < 1 / 2 - Real.exp (-t) := by linarith [exp_neg_lt_half ht']
    have h3 : 0 < 2 * t - 1 := by linarith
    positivity

theorem Kof_one : Kof 1 = Real.exp 1 / 2 := by simp [Kof]

theorem continuousOn_Kof : ContinuousOn Kof (Set.Ioi 0) := fun _ ht =>
  (hasDerivAt_Kof (ne_of_gt ht)).continuousAt.continuousWithinAt

theorem continuousOn_Gsp (s : Set ℝ) : ContinuousOn Gsp s := fun t _ =>
  (hasDerivAt_Gsp t).continuousAt.continuousWithinAt

theorem Kof_ge_quarter {t : ℝ} (ht : 0 < t) : t / 4 ≤ Kof t := by
  unfold Kof
  rw [le_div_iff₀ (by positivity)]
  nlinarith [Real.quadratic_le_exp_of_nonneg ht.le]

theorem exists_Kof_eq {K : ℝ} (hK : Real.exp 1 / 2 < K) : ∃ t ∈ Set.Ioi (1 : ℝ), Kof t = K := by
  set T := max (4 * K) 2
  have hT1 : 1 ≤ T := le_trans (by norm_num) (le_max_right _ _)
  have hKT : K ≤ Kof T := by
    have := Kof_ge_quarter (show 0 < T by linarith)
    have : 4 * K ≤ T := le_max_left _ _
    linarith
  have hcont : ContinuousOn Kof (Set.Icc 1 T) :=
    continuousOn_Kof.mono (fun _ hx => lt_of_lt_of_le one_pos hx.1)
  obtain ⟨t, ht, htK⟩ := intermediate_value_Icc hT1 hcont ⟨by rw [Kof_one]; exact hK.le, hKT⟩
  refine ⟨t, ?_, htK⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h
  · rw [Kof_one] at htK; linarith
  · exact h

/-- Inverse `t_*(K) > 1` of `Kof` on `(e / 2, ∞)`, satisfying `t_*(K) = log (2 a_*(K))`. -/
noncomputable def tStar (K : ℝ) : ℝ := Function.invFunOn Kof (Set.Ioi 1) K

theorem tStar_spec {K : ℝ} (hK : Real.exp 1 / 2 < K) : 1 < tStar K ∧ Kof (tStar K) = K :=
  Function.invFunOn_pos (exists_Kof_eq hK)

theorem one_lt_tStar {K : ℝ} (hK : Real.exp 1 / 2 < K) : 1 < tStar K := (tStar_spec hK).1

theorem Kof_tStar {K : ℝ} (hK : Real.exp 1 / 2 < K) : Kof (tStar K) = K := (tStar_spec hK).2

theorem exp_div_two_lt_Kof {t : ℝ} (ht : 1 < t) : Real.exp 1 / 2 < Kof t := by
  rw [← Kof_one]; exact Kof_strictMonoOn (le_refl (1 : ℝ)) ht.le ht

theorem tStar_Kof {t : ℝ} (ht : 1 < t) : tStar (Kof t) = t := by
  have h := tStar_spec (exp_div_two_lt_Kof ht)
  exact Kof_strictMonoOn.injOn h.1.le ht.le h.2

theorem le_tStar_iff {t K : ℝ} (ht : 1 ≤ t) (hK : Real.exp 1 / 2 < K) :
    t ≤ tStar K ↔ Kof t ≤ K := by
  have h := tStar_spec hK
  constructor
  · intro h'
    rw [← h.2]; exact Kof_strictMonoOn.monotoneOn ht h.1.le h'
  · intro h'
    by_contra hc
    push Not at hc
    have := Kof_strictMonoOn h.1.le ht hc
    rw [h.2] at this; linarith

theorem tStar_le_iff {t K : ℝ} (ht : 1 ≤ t) (hK : Real.exp 1 / 2 < K) :
    tStar K ≤ t ↔ K ≤ Kof t := by
  have h := tStar_spec hK
  constructor
  · intro h'
    rw [← h.2]; exact Kof_strictMonoOn.monotoneOn h.1.le ht h'
  · intro h'
    by_contra hc
    push Not at hc
    have := Kof_strictMonoOn ht h.1.le hc
    rw [h.2] at this; linarith

theorem tStar_strictMonoOn : StrictMonoOn tStar (Set.Ioi (Real.exp 1 / 2)) := by
  intro K₁ hK₁ K₂ hK₂ h
  by_contra hc
  push Not at hc
  have := (tStar_le_iff (one_lt_tStar hK₁).le hK₂).mp hc
  rw [Kof_tStar hK₁] at this; linarith

/-- Saddle point `a_*(K) = e^{t_*(K)} / 2`, unique root of `a_* = K log (2 a_*)` on `(e/2, ∞)`. -/
noncomputable def aStar (K : ℝ) : ℝ := Real.exp (tStar K) / 2

noncomputable def csp (K : ℝ) : ℝ := aStar K * (Real.log (2 * aStar K) / 2 - 1) + 1

noncomputable def cspCorr (K : ℝ) : ℝ := csp K - 1 / (4 * aStar K)

theorem csp_div_eq {K : ℝ} (hK : Real.exp 1 / 2 < K) : csp K / (2 * K) = Fsp (tStar K) := by
  obtain ⟨ht1, hKt⟩ := tStar_spec hK
  unfold csp Fsp aStar
  rw [show Real.log (2 * (Real.exp (tStar K) / 2)) = tStar K by simp [mul_div_cancel₀]]
  set t := tStar K
  clear_value t
  have ht0 : 0 < t := by linarith
  rw [← hKt]
  unfold Kof
  rw [Real.exp_neg]
  field_simp
  ring

theorem cspCorr_div_eq {K : ℝ} (hK : Real.exp 1 / 2 < K) :
    cspCorr K / (2 * K) = Gsp (tStar K) := by
  unfold cspCorr Gsp
  rw [sub_div, csp_div_eq hK]
  congr 1
  obtain ⟨ht1, hKt⟩ := tStar_spec hK
  unfold aStar
  set t := tStar K
  clear_value t
  have ht0 : 0 < t := by linarith
  rw [← hKt]
  unfold Kof
  rw [show Real.exp (2 * t) = Real.exp t * Real.exp t by rw [← Real.exp_add]; ring_nf]
  field_simp
  norm_num

theorem cspCorr_div_strictMonoOn :
    StrictMonoOn (fun K => cspCorr K / (2 * K)) (Set.Ioi (Real.exp 1 / 2)) := by
  intro K₁ hK₁ K₂ hK₂ h
  simp only
  rw [cspCorr_div_eq hK₁, cspCorr_div_eq hK₂]
  exact Gsp_strictMonoOn (one_lt_tStar hK₁).le (one_lt_tStar hK₂).le
    (tStar_strictMonoOn hK₁ hK₂ h)

theorem half_exp_one_lt {K : ℝ} (hK : 2 ≤ K) : Real.exp 1 / 2 < K := by
  have := Real.exp_one_lt_d9; linarith

theorem le_tStar_of_exp_le {K t : ℝ} (ht : 1 ≤ t) (hK : Real.exp 1 / 2 < K)
    (h : Real.exp t ≤ 2 * K * t) : t ≤ tStar K := by
  rw [le_tStar_iff ht hK]
  unfold Kof
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem tStar_le_of_le_exp {K t : ℝ} (ht : 1 ≤ t) (hK : Real.exp 1 / 2 < K)
    (h : 2 * K * t ≤ Real.exp t) : tStar K ≤ t := by
  rw [tStar_le_iff ht hK]
  unfold Kof
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem Fsp_ge_of {t E c : ℝ} (ht : 0 ≤ t) (hE : Real.exp t ≤ E)
    (h : c ≤ t * (t - 2) / 4 + t / E) : c ≤ Fsp t := by
  unfold Fsp
  rw [Real.exp_neg]
  have : t / E ≤ t * (Real.exp t)⁻¹ := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left ht (Real.exp_pos t) hE
  linarith

theorem Fsp_le_of {t E c : ℝ} (ht : 0 ≤ t) (hE0 : 0 < E) (hE : E ≤ Real.exp t)
    (h : t * (t - 2) / 4 + t / E ≤ c) : Fsp t ≤ c := by
  unfold Fsp
  rw [Real.exp_neg]
  have : t * (Real.exp t)⁻¹ ≤ t / E := by
    rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left ht hE0 hE
  linarith

theorem Gsp_ge_of {t E E' c : ℝ} (ht : 0 ≤ t) (hE'0 : 0 < E') (hE' : E' ≤ Real.exp t)
    (hE : Real.exp t ≤ E) (h : c ≤ t * (t - 2) / 4 + t / E - t / (2 * E' ^ 2)) : c ≤ Gsp t := by
  unfold Gsp
  have h1 := Fsp_ge_of ht hE (le_refl _)
  have h2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : t / (2 * Real.exp (2 * t)) ≤ t / (2 * E' ^ 2) := by
    rw [h2]
    apply div_le_div_of_nonneg_left ht (by positivity)
    have := pow_le_pow_left₀ hE'0.le hE' 2
    linarith
  linarith

theorem Gsp_le_of {t E E' c : ℝ} (ht : 0 ≤ t) (hE'0 : 0 < E') (hE' : E' ≤ Real.exp t)
    (hE : Real.exp t ≤ E) (h : t * (t - 2) / 4 + t / E' - t / (2 * E ^ 2) ≤ c) : Gsp t ≤ c := by
  unfold Gsp
  have h1 := Fsp_le_of ht hE'0 hE' (le_refl _)
  have h2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : t / (2 * E ^ 2) ≤ t / (2 * Real.exp (2 * t)) := by
    rw [h2]
    apply div_le_div_of_nonneg_left ht (by positivity)
    have := pow_le_pow_left₀ (Real.exp_pos t).le hE 2
    linarith
  linarith

/-- Certified Debye exponent thresholds for multipliers `m = 6`, `m = 3`, and `m = 3/2` given
`π² v_Cb(0) ≤ 2.4943551`. -/
theorem debye_thresholds_certified {debye : ℝ} (hd : debye ≤ 2.4943551) :
    6 * debye < 14.9662 ∧ 3 * debye < 7.4831 ∧ (3 / 2 : ℝ) * debye < 3.7416 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Degree-18 Taylor Enclosures at the 12 Bracketing Points -/

theorem exp_ge_m6_a : (6642.541129 : ℝ) ≤ Real.exp 8.80124987 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80124987 8 18 (by norm_num))

theorem exp_le_m6_a : Real.exp 8.80124987 ≤ 6642.541136 := by
  refine (exp_le_of_taylor 8.80124987 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m6_b : (6642.541860 : ℝ) ≤ Real.exp 8.80124998 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.80124998 8 18 (by norm_num))

theorem exp_le_m6_b : Real.exp 8.80124998 ≤ 6642.541867 := by
  refine (exp_le_of_taylor 8.80124998 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m6_s : (6642.867485 : ℝ) ≤ Real.exp 8.801299 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.801299 8 18 (by norm_num))

theorem exp_le_m6_s : Real.exp 8.801299 ≤ 6642.867492 := by
  refine (exp_le_of_taylor 8.801299 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m3_a : (705.104839 : ℝ) ≤ Real.exp 6.5583465 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 6.5583465 6 18 (by norm_num))

theorem exp_le_m3_a : Real.exp 6.5583465 ≤ 705.104840 := by
  refine (exp_le_of_taylor 6.5583465 6 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m3_b : (705.105544 : ℝ) ≤ Real.exp 6.5583475 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 6.5583475 6 18 (by norm_num))

theorem exp_le_m3_b : Real.exp 6.5583475 ≤ 705.105545 := by
  refine (exp_le_of_taylor 6.5583475 6 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m3_s : (705.161602 : ℝ) ≤ Real.exp 6.558427 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 6.558427 6 18 (by norm_num))

theorem exp_le_m3_s : Real.exp 6.558427 ≤ 705.161603 := by
  refine (exp_le_of_taylor 6.558427 6 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m15_a : (145.280448 : ℝ) ≤ Real.exp 4.978666 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 4.978666 4 18 (by norm_num))

theorem exp_le_m15_a : Real.exp 4.978666 ≤ 145.280449 := by
  refine (exp_le_of_taylor 4.978666 4 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m15_b : (145.280884 : ℝ) ≤ Real.exp 4.978669 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 4.978669 4 18 (by norm_num))

theorem exp_le_m15_b : Real.exp 4.978669 ≤ 145.280885 := by
  refine (exp_le_of_taylor 4.978669 4 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_m15_s : (145.400208 : ℝ) ≤ Real.exp 4.97949 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 4.97949 4 18 (by norm_num))

theorem exp_le_m15_s : Real.exp 4.97949 ≤ 145.400209 := by
  refine (exp_le_of_taylor 4.97949 4 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_t30 : (351.780358 : ℝ) ≤ Real.exp 5.863007 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 5.863007 5 18 (by norm_num))

theorem exp_le_t30 : Real.exp 5.863007 ≤ 351.780359 := by
  refine (exp_le_of_taylor 5.863007 5 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_t378_lo : (6655.174820 : ℝ) ≤ Real.exp 8.803150 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.803150 8 18 (by norm_num))

theorem exp_le_t378_lo : Real.exp 8.803150 ≤ 6655.174827 := by
  refine (exp_le_of_taylor 8.803150 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_ge_t378_hi : (6655.188130 : ℝ) ≤ Real.exp 8.803152 :=
  le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (le_exp_of_taylor 8.803152 8 18 (by norm_num))

theorem exp_le_t378_hi : Real.exp 8.803152 ≤ 6655.188137 := by
  refine (exp_le_of_taylor 8.803152 8 18 (by norm_num) (by norm_num) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-! ### Theorem 3: Root Enclosures and Positive Margins for `m = 6`, `m = 3`, and `m = 3/2` -/

/-- Generic root-bracketing lemma for `cspCorr K / (2 * K) = c` via `Gsp`. -/
theorem cspCorr_root_bracket {K c t₁ t₂ K₁ K₂ : ℝ} (hK : Real.exp 1 / 2 < K)
    (h : cspCorr K / (2 * K) = c) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hK₁ : K₁ ≤ Kof t₁) (hG₁ : Gsp t₁ ≤ c) (hK₂ : Kof t₂ ≤ K₂) (hG₂ : c ≤ Gsp t₂) :
    K₁ ≤ K ∧ K ≤ K₂ := by
  rw [cspCorr_div_eq hK] at h
  have h1 := one_lt_tStar hK
  constructor
  · by_contra hc
    push Not at hc
    have ht : tStar K < t₁ := by
      by_contra hc2
      push Not at hc2
      have h3 := (le_tStar_iff ht₁ hK).mp hc2
      linarith
    have h2 := Gsp_strictMonoOn h1.le ht₁ ht
    linarith
  · by_contra hc
    push Not at hc
    have ht : t₂ < tStar K := by
      by_contra hc2
      push Not at hc2
      have h3 := (tStar_le_iff ht₂ hK).mp hc2
      linarith
    have h2 := Gsp_strictMonoOn ht₂ h1.le ht
    linarith

/-- Baseline (`m = 6`) root enclosure: `(c_δ^sp(K) - 1/(4 a_*))/(2K) = 14.9662` implies
`K ∈ [377.36345, 377.36360]`. -/
theorem root_m6_mem {K : ℝ} (hK : Real.exp 1 / 2 < K) (h : cspCorr K / (2 * K) = 14.9662) :
    377.36345 ≤ K ∧ K ≤ 377.36360 :=
  cspCorr_root_bracket hK h (by norm_num) (by norm_num)
    (by unfold Kof; rw [le_div_iff₀ (by norm_num)]; linarith [exp_ge_m6_a])
    (Gsp_le_of (by norm_num) (by norm_num) exp_ge_m6_a exp_le_m6_a (by norm_num))
    (by unfold Kof; rw [div_le_iff₀ (by norm_num)]; linarith [exp_le_m6_b])
    (Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m6_b exp_le_m6_b (by norm_num))

/-- Baseline (`m = 6`) margin at `K ≥ 377.38`: `G_sp(t_*(K)) ≥ 14.9663`. -/
theorem Gsp_ge_at_377_38 {K : ℝ} (hK : 377.38 ≤ K) : 14.9663 ≤ Gsp (tStar K) := by
  have ht : (8.801299 : ℝ) ≤ tStar K :=
    le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by linarith))
      (by linarith [exp_le_m6_s])
  calc (14.9663 : ℝ) ≤ Gsp 8.801299 :=
        Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m6_s exp_le_m6_s (by norm_num)
    _ ≤ Gsp (tStar K) :=
        Gsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith) ht

/-- **Theorem 1 (`m = 3`) root enclosure**: `(c_δ^sp(K) - 1/(4 a_*))/(2K) = 7.4831` implies
`K ∈ [53.7562, 53.7565]`. -/
theorem root_m3_mem {K : ℝ} (hK : Real.exp 1 / 2 < K) (h : cspCorr K / (2 * K) = 7.4831) :
    53.7562 ≤ K ∧ K ≤ 53.7565 :=
  cspCorr_root_bracket hK h (by norm_num) (by norm_num)
    (by unfold Kof; rw [le_div_iff₀ (by norm_num)]; linarith [exp_ge_m3_a])
    (Gsp_le_of (by norm_num) (by norm_num) exp_ge_m3_a exp_le_m3_a (by norm_num))
    (by unfold Kof; rw [div_le_iff₀ (by norm_num)]; linarith [exp_le_m3_b])
    (Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m3_b exp_le_m3_b (by norm_num))

/-- Uniqueness of the `m = 3` threshold root on `(e / 2, ∞)`. -/
theorem root_m3_unique : ∃! K, Real.exp 1 / 2 < K ∧ cspCorr K / (2 * K) = 7.4831 := by
  have hmem : (7.4831 : ℝ) ∈ Set.Icc (Gsp 6.5583465) (Gsp 6.5583475) :=
    ⟨Gsp_le_of (by norm_num) (by norm_num) exp_ge_m3_a exp_le_m3_a (by norm_num),
     Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m3_b exp_le_m3_b (by norm_num)⟩
  obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc (show (6.5583465 : ℝ) ≤ 6.5583475 by norm_num)
    (continuousOn_Gsp _) hmem
  have ht1 : 1 < t := by linarith [ht.1]
  refine ⟨Kof t, ⟨exp_div_two_lt_Kof ht1, ?_⟩, ?_⟩
  · rw [cspCorr_div_eq (exp_div_two_lt_Kof ht1), tStar_Kof ht1]; exact hGt
  · rintro K' ⟨hK', hK'eq⟩
    have hKt : Real.exp 1 / 2 < Kof t := exp_div_two_lt_Kof ht1
    refine cspCorr_div_strictMonoOn.injOn hK' hKt ?_
    show cspCorr K' / (2 * K') = cspCorr (Kof t) / (2 * Kof t)
    rw [hK'eq, cspCorr_div_eq hKt, tStar_Kof ht1, hGt]

/-- **Theorem 1 (`m = 3`) margin at `K ≥ 53.76`**: `G_sp(t_*(K)) ≥ 7.4833`. -/
theorem Gsp_ge_at_53_76 {K : ℝ} (hK : 53.76 ≤ K) : 7.4833 ≤ Gsp (tStar K) := by
  have ht : (6.558427 : ℝ) ≤ tStar K :=
    le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by linarith))
      (by linarith [exp_le_m3_s])
  calc (7.4833 : ℝ) ≤ Gsp 6.558427 :=
        Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m3_s exp_le_m3_s (by norm_num)
    _ ≤ Gsp (tStar K) :=
        Gsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith) ht

/-- **Theorem 2 (`m = 3/2`) root enclosure**: `(c_δ^sp(K) - 1/(4 a_*))/(2K) = 3.7416` implies
`K ∈ [14.5902, 14.5905]`. -/
theorem root_m3_2_mem {K : ℝ} (hK : Real.exp 1 / 2 < K) (h : cspCorr K / (2 * K) = 3.7416) :
    14.5902 ≤ K ∧ K ≤ 14.5905 :=
  cspCorr_root_bracket hK h (by norm_num) (by norm_num)
    (by unfold Kof; rw [le_div_iff₀ (by norm_num)]; linarith [exp_ge_m15_a])
    (Gsp_le_of (by norm_num) (by norm_num) exp_ge_m15_a exp_le_m15_a (by norm_num))
    (by unfold Kof; rw [div_le_iff₀ (by norm_num)]; linarith [exp_le_m15_b])
    (Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m15_b exp_le_m15_b (by norm_num))

/-- Uniqueness of the `m = 3/2` threshold root on `(e / 2, ∞)`. -/
theorem root_m3_2_unique : ∃! K, Real.exp 1 / 2 < K ∧ cspCorr K / (2 * K) = 3.7416 := by
  have hmem : (3.7416 : ℝ) ∈ Set.Icc (Gsp 4.978666) (Gsp 4.978669) :=
    ⟨Gsp_le_of (by norm_num) (by norm_num) exp_ge_m15_a exp_le_m15_a (by norm_num),
     Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m15_b exp_le_m15_b (by norm_num)⟩
  obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc (show (4.978666 : ℝ) ≤ 4.978669 by norm_num)
    (continuousOn_Gsp _) hmem
  have ht1 : 1 < t := by linarith [ht.1]
  refine ⟨Kof t, ⟨exp_div_two_lt_Kof ht1, ?_⟩, ?_⟩
  · rw [cspCorr_div_eq (exp_div_two_lt_Kof ht1), tStar_Kof ht1]; exact hGt
  · rintro K' ⟨hK', hK'eq⟩
    have hKt : Real.exp 1 / 2 < Kof t := exp_div_two_lt_Kof ht1
    refine cspCorr_div_strictMonoOn.injOn hK' hKt ?_
    show cspCorr K' / (2 * K') = cspCorr (Kof t) / (2 * Kof t)
    rw [hK'eq, cspCorr_div_eq hKt, tStar_Kof ht1, hGt]

/-- **Theorem 2 (`m = 3/2`) margin at `K ≥ 14.60`**: `G_sp(t_*(K)) ≥ 3.7432` (a margin of
`1.6 × 10^{-3}` above `3.7416`, over `16×` wider than the baseline `10^{-4}` margin at `377.38`). -/
theorem Gsp_ge_at_14_60 {K : ℝ} (hK : 14.60 ≤ K) : 3.7432 ≤ Gsp (tStar K) := by
  have ht : (4.97949 : ℝ) ≤ tStar K :=
    le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by linarith))
      (by linarith [exp_le_m15_s])
  calc (3.7432 : ℝ) ≤ Gsp 4.97949 :=
        Gsp_ge_of (by norm_num) (by norm_num) exp_ge_m15_s exp_le_m15_s (by norm_num)
    _ ≤ Gsp (tStar K) :=
        Gsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith) ht

theorem Kstar_reduction_ratio :
    (377.38 : ℝ) / 14.60 = 18869 / 730 ∧ (25.8479 : ℝ) < 377.38 / 14.60 := by
  norm_num

/-! ### Theorem 4: Asymptotic Divergence `log ε_sharp → -∞` and `η_T^sharp → 0` for `K > 14.60` -/

/-- The sharpened Section-5 Peierls rate `ε_sharp = √(4 F_max max(s₁³, e s₂³)) · √δ` from
Theorem 2 (`s₁ = 2 R' + 4 L_c + 1`, `s₂ = 2 r' + 1`). -/
noncomputable def epsSharpScale (F_max s₁ s₂ δ : ℝ) : ℝ :=
  Real.sqrt (4 * F_max * max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3)) * Real.sqrt δ

/-- The sharpened Section-5 contour penalty `η_T^sharp = C_num / |log ε_sharp|`. -/
noncomputable def etaTSharp (C_num F_max s₁ s₂ δ : ℝ) : ℝ :=
  C_num / |Real.log (epsSharpScale F_max s₁ s₂ δ)|

theorem epsSharpScale_pos {F_max s₁ s₂ δ : ℝ} (hF : 0 < F_max) (hs₁ : 0 < s₁) (hδ : 0 < δ) :
    0 < epsSharpScale F_max s₁ s₂ δ := by
  unfold epsSharpScale
  have hm : 0 < max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hδ)

/-- Pointwise logarithmic upper bound on `ε_sharp` with spatial multiplier `3/2`:
`log ε_sharp ≤ c₀ + (3/2) log(1/m) + (3/2) log(log(1/m) + 1) + (1/2) log δ`. -/
theorem log_epsSharpScale_le {F_max m b₁ b₂ s₁ s₂ δ : ℝ} (hF : 0 < F_max)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hb₁ : 0 < b₁) (hs₁0 : 0 < s₁) (hs₂0 : 0 ≤ s₂)
    (hs₁ : s₁ ≤ b₁ * (Real.log (1 / m) + 1) / m) (hs₂ : s₂ ≤ b₂ * (Real.log (1 / m) + 1) / m)
    (hδ : 0 < δ) :
    Real.log (epsSharpScale F_max s₁ s₂ δ) ≤
      Real.log (4 * F_max * max (b₁ ^ 3) (Real.exp 1 * b₂ ^ 3)) / 2 +
        (3 / 2 : ℝ) * Real.log (1 / m) +
        (3 / 2 : ℝ) * Real.log (Real.log (1 / m) + 1) +
        Real.log δ / 2 := by
  set L := (Real.log (1 / m) + 1) / m
  have hy0 : 0 ≤ Real.log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm0]; linarith)
  have hLpos : 0 < L := by positivity
  have hs₁3 : s₁ ^ 3 ≤ b₁ ^ 3 * L ^ 3 := by
    calc s₁ ^ 3 ≤ (b₁ * L) ^ 3 := pow_le_pow_left₀ hs₁0.le (by simpa [L, mul_div_assoc] using hs₁) 3
      _ = b₁ ^ 3 * L ^ 3 := by ring
  have hs₂3 : Real.exp 1 * s₂ ^ 3 ≤ Real.exp 1 * b₂ ^ 3 * L ^ 3 := by
    have hpow : s₂ ^ 3 ≤ (b₂ * L) ^ 3 :=
      pow_le_pow_left₀ hs₂0 (by simpa [L, mul_div_assoc] using hs₂) 3
    calc Real.exp 1 * s₂ ^ 3 ≤ Real.exp 1 * (b₂ * L) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le
      _ = Real.exp 1 * b₂ ^ 3 * L ^ 3 := by ring
  have hmax_le : max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3) ≤
      max (b₁ ^ 3) (Real.exp 1 * b₂ ^ 3) * L ^ 3 := by
    refine max_le ?_ ?_
    · exact hs₁3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact hs₂3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  set C₀ := 4 * F_max * max (b₁ ^ 3) (Real.exp 1 * b₂ ^ 3)
  have hC₀ : 0 < C₀ := by
    have : 0 < max (b₁ ^ 3) (Real.exp 1 * b₂ ^ 3) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    positivity
  have hApos : 0 < 4 * F_max * max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3) := by
    have : 0 < max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    positivity
  have hAle : 4 * F_max * max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3) ≤ C₀ * L ^ 3 := by
    calc 4 * F_max * max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3)
        ≤ 4 * F_max * (max (b₁ ^ 3) (Real.exp 1 * b₂ ^ 3) * L ^ 3) :=
          mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = C₀ * L ^ 3 := by ring
  unfold epsSharpScale
  rw [Real.log_mul (Real.sqrt_pos.2 hApos).ne' (Real.sqrt_pos.2 hδ).ne',
    Real.log_sqrt hApos.le, Real.log_sqrt hδ.le]
  have hlogA : Real.log (4 * F_max * max (s₁ ^ 3) (Real.exp 1 * s₂ ^ 3)) ≤
      Real.log C₀ + 3 * Real.log (1 / m) + 3 * Real.log (Real.log (1 / m) + 1) := by
    refine (Real.log_le_log hApos hAle).trans_eq ?_
    rw [Real.log_mul hC₀.ne' (by positivity), Real.log_pow,
      Real.log_div (by positivity) hm0.ne']
    have hlogm : Real.log m = -Real.log (1 / m) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlogm]
    push_cast
    ring
  linarith

/-- **Theorem 4 (Sharpened Section-5 Peierls Regime for all `K > 14.60`)**.
For every `K > 14.60`, since `G_sp(t_*(K)) ≥ 3.7432 > 3.7416 > (3/2) · 2.49436`, let
`ε_K = (G_sp(t_*(K)) - 3.7416) / 2 > 0`. Under the standard screening-mass and scale bounds
(`0 < mt τ ≤ 1`, `log(1 / mt τ) ≤ log 2 + 2.49436 τ`, `s₁(τ), s₂(τ) ≤ bᵢ(log(1/mt τ)+1)/mt τ`)
and Lemma 2.6's saddle bound `δ(K, β) ≤ exp(-(2 K β)(G_sp(t_*(K)) - ε_K))`, for every `M : ℝ`
eventually in `β` (whenever `δ(K, β) > 0`) one has `log ε_sharp ≤ -M`. -/
theorem eventually_log_epsSharp_le {F_max b₁ b₂ K : ℝ} (hF : 0 < F_max) (hb₁ : 0 < b₁)
    (hK : 14.60 < K) {mt s₁ s₂ : ℝ → ℝ} {delta : ℝ → ℝ}
    (hmt : ∀ᶠ τ in atTop, 0 < mt τ ∧ mt τ ≤ 1 ∧ Real.log (1 / mt τ) ≤ Real.log 2 + 2.49436 * τ)
    (hs₁ : ∀ᶠ τ in atTop, 0 < s₁ τ ∧ s₁ τ ≤ b₁ * (Real.log (1 / mt τ) + 1) / mt τ)
    (hs₂ : ∀ᶠ τ in atTop, 0 ≤ s₂ τ ∧ s₂ τ ≤ b₂ * (Real.log (1 / mt τ) + 1) / mt τ)
    (hdelta : ∀ᶠ β in atTop,
      delta β ≤ Real.exp (-(2 * K * β) * ((Gsp (tStar K) + 3.7416) / 2)))
    (M : ℝ) :
    ∀ᶠ β in atTop, 0 < delta β →
      Real.log (epsSharpScale F_max (s₁ (K * β)) (s₂ (K * β)) (delta β)) ≤ -M := by
  have hK0 : 0 < K := by linarith
  have hG : 3.7432 ≤ Gsp (tStar K) := Gsp_ge_at_14_60 hK.le
  set εK := (Gsp (tStar K) - 3.7416) / 2
  have hεK : 0 < εK := by unfold εK; linarith
  have hτβ : Tendsto (fun β => K * β) atTop atTop := tendsto_id.const_mul_atTop hK0
  let c₁ := Real.log (4 * F_max * max (b₁ ^ 3) (Real.exp 1 * b₂ ^ 3)) / 2 +
    (3 / 2 : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Real.log 5
  have hlo : ∀ᶠ τ in atTop, Real.log τ ≤ εK / 3 * τ := by
    have h := Real.isLittleO_log_id_atTop.bound (show 0 < εK / 3 by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with τ h hτ
    simp only [norm_eq_abs, id] at h
    rwa [abs_of_nonneg (Real.log_nonneg hτ), abs_of_pos (by linarith)] at h
  have hτ_all : ∀ᶠ τ in atTop,
      (0 < mt τ ∧ mt τ ≤ 1 ∧ Real.log (1 / mt τ) ≤ Real.log 2 + 2.49436 * τ) ∧
      (0 < s₁ τ ∧ s₁ τ ≤ b₁ * (Real.log (1 / mt τ) + 1) / mt τ) ∧
      (0 ≤ s₂ τ ∧ s₂ τ ≤ b₂ * (Real.log (1 / mt τ) + 1) / mt τ) ∧
      1 ≤ τ ∧ Real.log τ ≤ εK / 3 * τ ∧ 2 * (c₁ + M) / εK ≤ τ :=
    hmt.and (hs₁.and (hs₂.and ((eventually_ge_atTop 1).and (hlo.and (eventually_ge_atTop _)))))
  filter_upwards [hτβ.eventually hτ_all, hdelta] with β ⟨⟨hm0, hm1, hy⟩, ⟨hs₁0, hs₁b⟩,
    ⟨hs₂0, hs₂b⟩, hτ1, hlogτ, hMτ⟩ hδ_ub hδ_pos
  have hlog_ep := log_epsSharpScale_le hF hm0 hm1 hb₁ hs₁0 hs₂0 hs₁b hs₂b hδ_pos
  have hy0 : 0 ≤ Real.log (1 / mt (K * β)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hm0]; linarith)
  have hδle : Real.log (delta β) / 2 ≤ -3.7416 * (K * β) - εK * (K * β) := by
    have heq : -(2 * K * β) * ((Gsp (tStar K) + 3.7416) / 2) =
        2 * (-3.7416 * (K * β) - εK * (K * β)) := by unfold εK; ring
    have hlogd : Real.log (delta β) ≤ 2 * (-3.7416 * (K * β) - εK * (K * β)) := by
      calc Real.log (delta β)
          ≤ Real.log (Real.exp (-(2 * K * β) * ((Gsp (tStar K) + 3.7416) / 2))) :=
            Real.log_le_log hδ_pos hδ_ub
        _ = -(2 * K * β) * ((Gsp (tStar K) + 3.7416) / 2) := Real.log_exp _
        _ = 2 * (-3.7416 * (K * β) - εK * (K * β)) := heq
    linarith
  have hyl : Real.log (Real.log (1 / mt (K * β)) + 1) ≤ Real.log 5 + Real.log (K * β) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    have := Real.log_two_lt_d9
    linarith
  have hlog_term : (3 / 2 : ℝ) * Real.log (K * β) ≤ (εK * (K * β)) / 2 := by
    have : (3 / 2 : ℝ) * (εK / 3 * (K * β)) = (εK * (K * β)) / 2 := by ring
    linarith
  have hM' : c₁ + M ≤ (εK * (K * β)) / 2 := by
    have h1 := (div_le_iff₀ hεK).1 hMτ
    linarith
  dsimp only [c₁] at hM'
  linarith

/-- Corollary of Theorem 4: for every `K > 14.60` and every `η > 0`, eventually in `β` (whenever
`δ(K, β) > 0`), both `ε_sharp ≤ 1 / 2` and `η_T^sharp ≤ η` hold simultaneously. -/
theorem eventually_regime_sharp {C_num F_max b₁ b₂ K : ℝ} (hC : 0 < C_num) (hF : 0 < F_max)
    (hb₁ : 0 < b₁) (hK : 14.60 < K) {mt s₁ s₂ delta : ℝ → ℝ}
    (hmt : ∀ᶠ τ in atTop, 0 < mt τ ∧ mt τ ≤ 1 ∧ Real.log (1 / mt τ) ≤ Real.log 2 + 2.49436 * τ)
    (hs₁ : ∀ᶠ τ in atTop, 0 < s₁ τ ∧ s₁ τ ≤ b₁ * (Real.log (1 / mt τ) + 1) / mt τ)
    (hs₂ : ∀ᶠ τ in atTop, 0 ≤ s₂ τ ∧ s₂ τ ≤ b₂ * (Real.log (1 / mt τ) + 1) / mt τ)
    (hdelta : ∀ᶠ β in atTop,
      delta β ≤ Real.exp (-(2 * K * β) * ((Gsp (tStar K) + 3.7416) / 2)))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β in atTop, 0 < delta β →
      epsSharpScale F_max (s₁ (K * β)) (s₂ (K * β)) (delta β) ≤ 1 / 2 ∧
      etaTSharp C_num F_max (s₁ (K * β)) (s₂ (K * β)) (delta β) ≤ η := by
  set M := max (Real.log 2) (C_num / η)
  have hM_log2 : Real.log 2 ≤ M := le_max_left _ _
  have hM_C : C_num / η ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hC hη) hM_C
  have hτβ : Tendsto (fun β => K * β) atTop atTop := tendsto_id.const_mul_atTop (by linarith)
  filter_upwards [eventually_log_epsSharp_le hF hb₁ hK hmt hs₁ hs₂ hdelta M,
    hτβ.eventually hs₁] with β hlog ⟨hs₁0, _⟩ hδ
  have hL := hlog hδ
  have heps_pos := epsSharpScale_pos (s₂ := s₂ (K * β)) hF hs₁0 hδ
  refine ⟨?_, ?_⟩
  · have hle : Real.log (epsSharpScale F_max (s₁ (K * β)) (s₂ (K * β)) (delta β)) ≤
        Real.log (1 / 2) := by
      rw [one_div, Real.log_inv]; linarith
    exact (Real.log_le_log_iff heps_pos (by norm_num)).1 hle
  · unfold etaTSharp
    have habs : M ≤ |Real.log (epsSharpScale F_max (s₁ (K * β)) (s₂ (K * β)) (delta β))| := by
      rw [abs_of_neg (by linarith)]; linarith
    calc C_num / |Real.log (epsSharpScale F_max (s₁ (K * β)) (s₂ (K * β)) (delta β))|
        ≤ C_num / M := div_le_div_of_nonneg_left hC.le hM_pos habs
      _ ≤ C_num / (C_num / η) :=
          div_le_div_of_nonneg_left hC.le (div_pos hC hη) hM_C
      _ = η := div_div_cancel₀ hC.ne'

end SaddleAndThresholds

/-! ## Part VI: All-Coupling Area-Law, String-Tension Gain, and Binding-Scale Consequences -/

section AllCouplingConsequences

/-- Abstract all-coupling area-law proposition matching `U1.AreaLaw` (Theorem 1.2, assertion 1). -/
def AreaLawProp (AreaLawAt : ℝ → ℝ → ℕ → ℝ → Prop) : Prop :=
  ∃ c : ℝ, ∀ β : ℝ, 0 < β → ∃ σ : ℝ, 0 < σ ∧ ∃ R₁ : ℕ, AreaLawAt β σ R₁ c

/-- Explicit weak-coupling string-tension formula from Theorem 1.2, assertion 2:
`σ_explicit(K, β) = 1.35·10⁻⁴ · (1/4) · 1.6·10⁻¹⁹ · (K β)^{-1/2} · exp(-2.49436 K β)`. -/
noncomputable def sigmaExplicit (K β : ℝ) : ℝ :=
  1.35e-4 * (1 / 4) * 1.6e-19 * (K * β) ^ (-(1 : ℝ) / 2) * Real.exp (-2.49436 * (K * β))

/-- Abstract explicit area-law proposition at threshold `K_thresh` matching `U1.AreaLawExplicit`
(Theorem 1.2, assertion 2, where Tomar's baseline sets `K_thresh = 377.38`). -/
def AreaLawExplicitAt (AreaLawAt : ℝ → ℝ → ℕ → ℝ → Prop) (K_thresh : ℝ) : Prop :=
  ∃ c : ℝ, ∀ K : ℝ, K_thresh < K → ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ σ : ℝ → ℝ, ∃ R₁ : ℝ → ℕ,
    (∀ β, β₀ ≤ β → sigmaExplicit K β ≤ σ β) ∧
    ∀ β, 0 < β → AreaLawAt β (σ (max β β₀)) (R₁ (max β β₀)) c

/-- Lowering `K_thresh` strictly strengthens `AreaLawExplicitAt`. -/
theorem areaLawExplicitAt_mono {AreaLawAt : ℝ → ℝ → ℕ → ℝ → Prop} {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂)
    (h : AreaLawExplicitAt AreaLawAt K₁) : AreaLawExplicitAt AreaLawAt K₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun K hK₂ => hc K (lt_of_le_of_lt hK hK₂)⟩

/-- **Theorem 5(a)**: The sharpened explicit theorem `AreaLawExplicitAt 14.60` implies the
all-coupling area law `AreaLawProp` at every `β > 0` (instantiating at `K = 15 > 14.60`). -/
theorem areaLaw_of_explicit_14_60 {AreaLawAt : ℝ → ℝ → ℕ → ℝ → Prop}
    (h : AreaLawExplicitAt AreaLawAt 14.60) : AreaLawProp AreaLawAt := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨β₀, _, σ, R₁, hσ, hlaw⟩ := hc 15 (by norm_num)
  refine ⟨c, fun β hβ => ⟨σ (max β β₀), ?_, R₁ (max β β₀), hlaw β hβ⟩⟩
  have hm : (0 : ℝ) < 15 * max β β₀ := mul_pos (by norm_num) (lt_max_of_lt_left hβ)
  unfold sigmaExplicit at hσ
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hm _))
    (Real.exp_pos _)) (hσ (max β β₀) (le_max_right _ _))

/-- **Theorem 5(b) (Exponential Weak-Coupling String-Tension Gain)**:
For every `β > 0`, lowering `K_*` from `377.38` to `14.60` improves the explicit string-tension
exponent slope from `2.49436 × 377.38 = 941.3215768` to `2.49436 × 14.60 = 36.417656`, giving an
exact improvement ratio exceeding `5 * exp(904.9039 * β)`. -/
theorem sigma_explicit_gain_ratio {β : ℝ} (hβ : 0 < β) :
    5 * Real.exp (904.9039 * β) < sigmaExplicit 14.60 β / sigmaExplicit 377.38 β := by
  unfold sigmaExplicit
  set C₀ : ℝ := 1.35e-4 * (1 / 4) * 1.6e-19
  have hC₀ : 0 < C₀ := by positivity
  have hr₁ : (14.60 * β) ^ (-(1 : ℝ) / 2) = 14.60 ^ (-(1 : ℝ) / 2) * β ^ (-(1 : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) hβ.le
  have hr₂ : (377.38 * β) ^ (-(1 : ℝ) / 2) = 377.38 ^ (-(1 : ℝ) / 2) * β ^ (-(1 : ℝ) / 2) :=
    Real.mul_rpow (by norm_num) hβ.le
  have hβr : β ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
  have h377r : (0 : ℝ) < 377.38 ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hratio_eq :
      C₀ * (14.60 * β) ^ (-(1 : ℝ) / 2) * Real.exp (-2.49436 * (14.60 * β)) /
        (C₀ * (377.38 * β) ^ (-(1 : ℝ) / 2) * Real.exp (-2.49436 * (377.38 * β))) =
      (14.60 ^ (-(1 : ℝ) / 2) / 377.38 ^ (-(1 : ℝ) / 2)) *
        Real.exp ((2.49436 * (377.38 - 14.60)) * β) := by
    rw [hr₁, hr₂]
    have hexp : Real.exp (-2.49436 * (14.60 * β)) / Real.exp (-2.49436 * (377.38 * β)) =
        Real.exp ((2.49436 * (377.38 - 14.60)) * β) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hexp]
    field_simp [hC₀.ne', hβr, h377r.ne', (Real.exp_pos _).ne']
  rw [hratio_eq]
  have hpref : (5 : ℝ) < 14.60 ^ (-(1 : ℝ) / 2) / 377.38 ^ (-(1 : ℝ) / 2) := by
    have h1 : (14.60 : ℝ) ^ (-(1 : ℝ) / 2) / 377.38 ^ (-(1 : ℝ) / 2) =
        (377.38 / 14.60) ^ ((1 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num),
        inv_div_inv, ← Real.div_rpow (by norm_num) (by norm_num)]
    rw [h1, ← Real.sqrt_eq_rpow]
    have h5 : (5 : ℝ) = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h5]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp_lt : Real.exp (904.9039 * β) < Real.exp ((2.49436 * (377.38 - 14.60)) * β) := by
    apply Real.exp_lt_exp.2
    nlinarith
  exact mul_lt_mul'' hpref hexp_lt (by norm_num) (Real.exp_pos _).le

/-- **Theorem 5(c) (Collapse of the Section-5 Intermediate-Coupling Binding Scale)**:
Comparing the Section-5 Peierls excess rate `γ_T(K) = G_sp(t_*(K)) - threshold` between the
baseline `m = 6` (`threshold = 14.9662`) at `K = 378` and Theorem 2 `m = 3/2` (`threshold = 3.7416`)
at `K = 30` and `K = 378` certifies:
1. `G_sp(t_*(30)) - 3.7416 > 261 * (G_sp(t_*(378)) - 14.9662)` (`> 261×` reduction in `τ_bind`),
2. `30 * (G_sp(t_*(30)) - 3.7416) > 20.7 * (378 * (G_sp(t_*(378)) - 14.9662))` (`> 20.7×` reduction
   in `β_bind = τ_bind / K`),
3. `G_sp(t_*(378)) - 3.7416 > 1514 * (G_sp(t_*(378)) - 14.9662)` (`> 1514×` reduction at fixed
   `K = 378`). -/
theorem binding_margin_collapse :
    0 < Gsp (tStar 378) - 14.9662 ∧
    261 * (Gsp (tStar 378) - 14.9662) < Gsp (tStar 30) - 3.7416 ∧
    20.7 * (378 * (Gsp (tStar 378) - 14.9662)) < 30 * (Gsp (tStar 30) - 3.7416) ∧
    1514 * (Gsp (tStar 378) - 14.9662) < Gsp (tStar 378) - 3.7416 := by
  have ht30 : (5.863007 : ℝ) ≤ tStar 30 :=
    le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by norm_num))
      (by linarith [exp_le_t30])
  have ht378_lo : (8.803150 : ℝ) ≤ tStar 378 :=
    le_tStar_of_exp_le (by norm_num) (half_exp_one_lt (by norm_num))
      (by linarith [exp_le_t378_lo])
  have ht378_hi : tStar 378 ≤ 8.803152 :=
    tStar_le_of_le_exp (by norm_num) (half_exp_one_lt (by norm_num))
      (by linarith [exp_ge_t378_hi])
  have hG30 : (5.678852 : ℝ) ≤ Gsp (tStar 30) :=
    calc (5.678852 : ℝ) ≤ Gsp 5.863007 :=
          Gsp_ge_of (by norm_num) (by norm_num) exp_ge_t30 exp_le_t30 (by norm_num)
      _ ≤ Gsp (tStar 30) :=
          Gsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith) ht30
  have hG378_lo : (14.973610 : ℝ) ≤ Gsp (tStar 378) :=
    calc (14.973610 : ℝ) ≤ Gsp 8.803150 :=
          Gsp_ge_of (by norm_num) (by norm_num) exp_ge_t378_lo exp_le_t378_lo (by norm_num)
      _ ≤ Gsp (tStar 378) :=
          Gsp_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith) ht378_lo
  have hG378_hi : Gsp (tStar 378) ≤ 14.973618 :=
    calc Gsp (tStar 378) ≤ Gsp 8.803152 :=
          Gsp_strictMonoOn.monotoneOn (by simp; linarith) (by norm_num) ht378_hi
      _ ≤ 14.973618 :=
          Gsp_le_of (by norm_num) (by norm_num) exp_ge_t378_hi exp_le_t378_hi (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end AllCouplingConsequences

end YMB18

#print axioms YMB18.animal_count_le
#print axioms YMB18.peierls_parts_max
#print axioms YMB18.CoarseBox3D.card_sites_of_common_plaq_le_two
#print axioms YMB18.CoarseBox3D.distInf_le_one_of_common_plaq
#print axioms YMB18.peierls_parts_plaquette
#print axioms YMB18.root_m3_mem
#print axioms YMB18.Gsp_ge_at_53_76
#print axioms YMB18.root_m3_2_mem
#print axioms YMB18.Gsp_ge_at_14_60
#print axioms YMB18.eventually_log_epsSharp_le
#print axioms YMB18.eventually_regime_sharp
#print axioms YMB18.areaLaw_of_explicit_14_60
#print axioms YMB18.sigma_explicit_gain_ratio
#print axioms YMB18.binding_margin_collapse
