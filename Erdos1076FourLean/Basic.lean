/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Erdos1076FourLean.Defs

/-!
A proof of `Erdos1076.erdos_1076.variants.four` (Brown–Erdős–Sós):
`ex₃(n, F₄) ~ n² / 6`.

* Upper bound: in a family with no 4 vertices spanning 2 triples, distinct triples share at
  most one vertex, so their 2-subsets are disjoint and `3 |H| ≤ C(n,2)`.
* Lower bound: the triples `{a,b,c} ⊆ Fin n` with `a + b + c = 0` in `Fin n` (arithmetic
  mod `n`). A pair determines the third point, so the family is admissible, and every pair
  `{a,b}` with `-(a+b) ∉ {a,b}` (all but at most `n` pairs) lies in one of its triples, so
  `3 |T| ≥ C(n,2) - n`.
-/

@[expose] public section

namespace Erdos1076Four

open Finset Filter Asymptotics
open Fin.CommRing

variable {n : ℕ}

/-- Two distinct triples that meet in at least two points span exactly four points. -/
lemma card_union_eq_four {V : Type*} [DecidableEq V] {e f : Finset V} (he : e.card = 3)
    (hf : f.card = 3) (hef : e ≠ f) (h2 : 2 ≤ (e ∩ f).card) : (e ∪ f).card = 4 := by
  have hu := card_union_add_card_inter e f
  have hlt : e.card < (e ∪ f).card := by
    apply card_lt_card
    refine ⟨subset_union_left, fun h => hef ?_⟩
    have hfe : f ⊆ e := fun x hx => h (mem_union_right _ hx)
    exact (eq_of_subset_of_card_le hfe (by omega)).symm
  omega

/-- Admissible families: the 2-subsets of distinct triples are disjoint. -/
lemma three_mul_card_le (H : Finset (Finset (Fin n))) (hH : H ⊆ (univ : Finset (Fin n)).powersetCard 3)
    (hP : ¬ H.ContainsSubgraph 4 2) : 3 * H.card ≤ n.choose 2 := by
  have h3 : ∀ e ∈ H, e.card = 3 := fun e he => (mem_powersetCard.1 (hH he)).2
  have hdisj : (H : Set (Finset (Fin n))).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hef
    rw [Function.onFun, disjoint_left]
    intro p hpe hpf
    rw [mem_powersetCard] at hpe hpf
    have h2 : 2 ≤ (e ∩ f).card := by
      rw [← hpe.2]; exact card_le_card (subset_inter hpe.1 hpf.1)
    have h4 := card_union_eq_four (h3 e he) (h3 f hf) hef h2
    apply hP
    refine ⟨e ∪ f, h4, ?_⟩
    have hsub : ({e, f} : Finset (Finset (Fin n))) ⊆ {g ∈ H | g ⊆ e ∪ f} := by
      intro g hg
      rw [mem_insert, mem_singleton] at hg
      rw [mem_filter]
      rcases hg with rfl | rfl
      · exact ⟨he, subset_union_left⟩
      · exact ⟨hf, subset_union_right⟩
    have := card_le_card hsub
    rwa [card_pair hef] at this
  have hcard : (H.biUnion fun e => e.powersetCard 2).card = 3 * H.card := by
    rw [card_biUnion hdisj, sum_congr rfl (fun e he => by rw [card_powersetCard, h3 e he]),
      sum_const, smul_eq_mul]
    simp [mul_comm]
  have hsub : (H.biUnion fun e => e.powersetCard 2) ⊆ (univ : Finset (Fin n)).powersetCard 2 := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨e, -, hp⟩ := hp
    rw [mem_powersetCard] at hp ⊢
    exact ⟨subset_univ _, hp.2⟩
  have := card_le_card hsub
  rw [hcard, card_powersetCard, card_univ, Fintype.card_fin] at this
  exact this

lemma ex_le (n : ℕ) : 3 * Erdos1076.ex n 4 ≤ n.choose 2 := by
  unfold Erdos1076.ex Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  rw [mul_comm, ← Nat.le_div_iff_mul_le (by norm_num)]
  apply Finset.sup_le
  intro H hH
  simp only [Finset.mem_filter, Finset.mem_powerset] at hH
  rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  exact three_mul_card_le H hH.1 hH.2

section lower

variable [NeZero n]

/-- The zero-sum triples of `Fin n`. -/
def T (n : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard 3).filter (fun e => ∑ x ∈ e, x = 0)

lemma T_subset : T n ⊆ (univ : Finset (Fin n)).powersetCard 3 := filter_subset _ _

lemma T_admissible : ¬ (T n).ContainsSubgraph 4 2 := by
  rintro ⟨S, hS, h2⟩
  obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.1 (by omega : 1 < #{e ∈ T n | e ⊆ S})
  rw [mem_filter] at he hf
  have he3 : e.card = 3 := (mem_powersetCard.1 (T_subset he.1)).2
  have hf3 : f.card = 3 := (mem_powersetCard.1 (T_subset hf.1)).2
  have hes : ∑ x ∈ e, x = 0 := (mem_filter.1 he.1).2
  have hfs : ∑ x ∈ f, x = 0 := (mem_filter.1 hf.1).2
  have hu : (e ∪ f).card ≤ 4 := hS ▸ card_le_card (union_subset he.2 hf.2)
  have hi := card_union_add_card_inter e f
  have hlt : (e ∩ f).card < e.card := by
    apply card_lt_card
    refine ⟨inter_subset_left, fun h => hef ?_⟩
    have hef' : e ⊆ f := fun x hx => (mem_inter.1 (h hx)).2
    exact eq_of_subset_of_card_le hef' (by omega)
  have hi2 : (e ∩ f).card = 2 := by omega
  have hce : (e \ (e ∩ f)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_left]; omega
  have hcf : (f \ (e ∩ f)).card = 1 := by
    rw [card_sdiff_of_subset inter_subset_right]; omega
  obtain ⟨c, hc⟩ := card_eq_one.1 hce
  obtain ⟨d, hd⟩ := card_eq_one.1 hcf
  have se := sum_sdiff (f := fun x : Fin n => x) (inter_subset_left : e ∩ f ⊆ e)
  have sf := sum_sdiff (f := fun x : Fin n => x) (inter_subset_right : e ∩ f ⊆ f)
  rw [hc, sum_singleton, hes] at se
  rw [hd, sum_singleton, hfs] at sf
  have hcd : c = d := by
    have := se.trans sf.symm
    exact add_right_cancel this
  have hcmem : c ∈ e \ (e ∩ f) := by rw [hc]; exact mem_singleton_self c
  have hdmem : d ∈ f \ (e ∩ f) := by rw [hd]; exact mem_singleton_self d
  simp only [Finset.mem_sdiff] at hcmem hdmem
  subst hcd
  exact hcmem.2 (mem_inter.2 ⟨hcmem.1, hdmem.1⟩)

/-- Pairs whose completing point is new. -/
def good (n : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard 2).filter (fun p => -(∑ x ∈ p, x) ∉ p)

lemma good_card_le : (good n).card ≤ 3 * (T n).card := by
  have hsub : good n ⊆ (T n).biUnion fun e => e.powersetCard 2 := by
    intro p hp
    rw [good, mem_filter, mem_powersetCard] at hp
    rw [mem_biUnion]
    refine ⟨insert (-(∑ x ∈ p, x)) p, ?_, ?_⟩
    · rw [T, mem_filter, mem_powersetCard, sum_insert hp.2, card_insert_of_notMem hp.2, hp.1.2]
      exact ⟨⟨subset_univ _, rfl⟩, neg_add_cancel _⟩
    · rw [mem_powersetCard]
      exact ⟨subset_insert _ _, hp.1.2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl (fun e he => by
    rw [card_powersetCard, (mem_powersetCard.1 (T_subset he)).2])]
  simp [mul_comm]

lemma bad_card_le :
    (((univ : Finset (Fin n)).powersetCard 2).filter (fun p => ¬ (-(∑ x ∈ p, x) ∉ p))).card ≤ n := by
  have hsub : ((univ : Finset (Fin n)).powersetCard 2).filter (fun p => ¬ (-(∑ x ∈ p, x) ∉ p)) ⊆
      (univ : Finset (Fin n)).image (fun a => ({a, -(a + a)} : Finset (Fin n))) := by
    intro p hp
    rw [mem_filter, mem_powersetCard, not_not] at hp
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hp.1.2
    rw [sum_pair hab] at hp
    rw [mem_image]
    have hm := hp.2
    rw [mem_insert, mem_singleton] at hm
    rcases hm with h | h
    · refine ⟨a, mem_univ _, ?_⟩
      have : b = -(a + a) := by linear_combination -h
      rw [this]
    · refine ⟨b, mem_univ _, ?_⟩
      have : a = -(b + b) := by linear_combination -h
      rw [this, pair_comm]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp

lemma choose_le_three_mul_T : n.choose 2 ≤ 3 * (T n).card + n := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard 2)
    (fun p => -(∑ x ∈ p, x) ∉ p)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h
  have h1 := good_card_le (n := n)
  have h2 := bad_card_le (n := n)
  rw [good] at h1
  omega

lemma T_card_le_ex : (T n).card ≤ Erdos1076.ex n 4 := by
  unfold Erdos1076.ex Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨T_subset, T_admissible⟩

end lower

lemma choose_le_three_mul_ex (hn : 0 < n) : n.choose 2 ≤ 3 * Erdos1076.ex n 4 + n := by
  have : NeZero n := ⟨by omega⟩
  have := choose_le_three_mul_T (n := n)
  have := T_card_le_ex (n := n)
  omega

lemma ex_abs_sub_le (hn : 0 < n) :
    |(Erdos1076.ex n 4 : ℝ) - (n : ℝ) ^ 2 / 6| ≤ (n : ℝ) / 2 := by
  have hup : ((3 * Erdos1076.ex n 4 : ℕ) : ℝ) ≤ (n.choose 2 : ℕ) := by exact_mod_cast ex_le n
  have hlo : ((n.choose 2 : ℕ) : ℝ) ≤ ((3 * Erdos1076.ex n 4 + n : ℕ) : ℝ) := by
    exact_mod_cast choose_le_three_mul_ex hn
  rw [Nat.cast_choose_two] at hup hlo
  push_cast at hup hlo
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le]
  constructor <;> nlinarith

theorem erdos_1076_four :
    (fun n : ℕ ↦ (Erdos1076.ex n 4 : ℝ)) ~[atTop] fun n ↦ (n : ℝ) ^ 2 / 6 := by
  unfold IsEquivalent
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈3 / c⌉₊] with n hn1 hnc
  have h := ex_abs_sub_le (n := n) (by omega)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hc3 : 3 / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnc)
  have h3 : 3 ≤ c * n := by
    have := mul_le_mul_of_nonneg_left hc3 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 6)]
  refine h.trans ?_
  nlinarith

end Erdos1076Four
