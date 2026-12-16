module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite comparison lemmas for zero-slack relatively smart learning.
All probabilities and weights are real. The paper explains the sampling models. -/

@[expose] public section

open Finset
noncomputable section
namespace ZeroSlack

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Bernoulli's inequality, including the negative increments used for the block sizes. -/
theorem bern (x : ℝ) (hx : 0 ≤ 1 + x) (n : ℕ) :
    1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hb : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right ih hx]

/-- Test and training mistakes on the two sides of a fair switch. -/
def cost (a b : Bool) : ℝ :=
  (3/2 : ℝ) ^ a.toNat / (3/2 : ℝ) ^ (2 * b.toNat)

theorem cost_switch (a b : Bool) : cost a b + cost b a ≤ 2 := by
  cases a <;> cases b <;> norm_num [cost]

theorem cost_bound (t u m : ℕ) :
    (t : ℝ) - 2 * u ≤ 2 * m + 2 * ((3/2 : ℝ) ^ t / (3/2 : ℝ) ^ (2*u)) / 2^m := by
  by_cases h : 2 * u + 2 * m ≤ t
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, pow_add, mul_assoc, mul_div_cancel_left₀ _ (by positivity : (3/2:ℝ)^(2*u) ≠ 0)]
    have hpow : (2:ℝ)^m ≤ (3/2:ℝ)^(2*m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hb : 1 + (j : ℝ) * (1/2) ≤ (3/2:ℝ)^j := by
      convert bern (1/2) (by norm_num) j using 1
      norm_num
    push_cast
    have hq : (3/2:ℝ)^j ≤ ((3/2:ℝ)^(2*m) * (3/2:ℝ)^j) / 2^m := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    rw [mul_div_assoc]
    linarith
  · have h' : (t : ℝ) < 2 * u + 2 * m := by exact_mod_cast (lt_of_not_ge h)
    exact le_trans (by linarith : (t : ℝ) - 2 * u ≤ 2 * m) (le_add_of_nonneg_right (by positivity))

variable {k m : ℕ}

def switches (a b : Bits k) (s : Bits k) : Bits k := fun i => if s i then a i else b i

def mistakes (v : Bits k) : ℕ := ∑ i, (v i).toNat

def potential (a b : Bits k) (s : Bits k) : ℝ :=
  ∏ i, cost (switches a b s i) (switches b a s i)

theorem potential_sum (a b : Bits k) :
    ∑ s : Bits k, potential a b s ≤ (2:ℝ)^k := by
  let f (i : Fin k) (w : Bool) := if w then cost (a i) (b i) else cost (b i) (a i)
  have hf (i : Fin k) (s : Bits k) :
      cost (switches a b s i) (switches b a s i) = f i (s i) := by
    simp only [switches, f]
    cases s i <;> rfl
  simp only [potential, hf]
  rw [← Fintype.prod_sum]
  calc
    _ ≤ ∏ _ : Fin k, (2:ℝ) := by
      apply prod_le_prod
      · intro i _
        apply sum_nonneg
        intro w _
        unfold f cost
        split <;> positivity
      · intro i _
        simpa [f, Fintype.sum_bool, add_comm] using cost_switch (a i) (b i)
    _ = _ := by simp

theorem potential_value (a b : Bits k) (s : Bits k) :
    potential a b s =
      (3/2:ℝ)^mistakes (switches a b s) / (3/2:ℝ)^(2 * mistakes (switches b a s)) := by
  simp only [potential, cost, prod_div_distrib, mistakes, Finset.mul_sum,
    prod_pow_eq_pow_sum]

/-- The message may depend arbitrarily on the full switch vector. -/
theorem coding (a b : Bits m → Bits k) (msg : Bits k → Bits m) :
    ∑ s : Bits k, ((mistakes (switches (a (msg s)) (b (msg s)) s) : ℝ)
        - 2 * mistakes (switches (b (msg s)) (a (msg s)) s)) ≤
    (2:ℝ)^k * (2 * m + 2) := by
  have hp : ∑ s : Bits k, potential (a (msg s)) (b (msg s)) s ≤ (2:ℝ)^m * 2^k := by
    calc
      _ ≤ ∑ s : Bits k, ∑ y : Bits m, potential (a y) (b y) s := by
        apply sum_le_sum
        intro s _
        apply single_le_sum (f := fun y => potential (a y) (b y) s) _ (mem_univ (msg s))
        intro y _
        exact prod_nonneg fun _ _ => by unfold cost; positivity
      _ = _ := sum_comm
      _ ≤ ∑ _ : Bits m, (2:ℝ)^k := sum_le_sum fun y _ => potential_sum (a y) (b y)
      _ = _ := by simp [Bits]
  calc
    _ ≤ ∑ s : Bits k, ((2:ℝ)*m + 2 * potential (a (msg s)) (b (msg s)) s / 2^m) := by
      apply sum_le_sum
      intro s _
      rw [potential_value]
      exact cost_bound _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      simp only [div_eq_mul_inv, ← sum_mul, ← Finset.mul_sum]
      rw [← div_eq_mul_inv]
      simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
      have hh : 2 * (∑ s : Bits k, potential (a (msg s)) (b (msg s)) s) / 2^m ≤ 2 * 2^k := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith

/-- The per-pool coding bound applies to targets selected *after* the switch.
`test` records their test errors. Each input index tuple has its own decoder. -/
theorem pool {J : Type} [Fintype J] (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
    (a b : J → Bits m → Bits k) (msg : J → Bits k → Bits m)
    (test : Bits k → ℝ) (loss : J → Bits k → ℝ) (cap : ℝ)
    (sound : ∀ s, ∑ j, w j * loss j s ≤ cap)
    (compare : ∀ j s, test s ≤
      (mistakes (switches (a j (msg j s)) (b j (msg j s)) s) : ℝ) -
      2 * mistakes (switches (b j (msg j s)) (a j (msg j s)) s) + 2 * loss j s) :
    ∑ s, test s ≤ (2:ℝ)^k * (2 * m + 2 + 2 * cap) := by
  let sc (j : J) (s : Bits k) : ℝ :=
    (mistakes (switches (a j (msg j s)) (b j (msg j s)) s) : ℝ) -
      2 * mistakes (switches (b j (msg j s)) (a j (msg j s)) s)
  have h (s : Bits k) : test s ≤ ∑ j, w j * sc j s + 2 * cap := by
    have h' := sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (compare j s) (hw j))
    change ∑ j, w j * test s ≤ ∑ j, w j * (sc j s + 2 * loss j s) at h'
    simp only [mul_add, mul_left_comm (w _) 2, sum_add_distrib,
      ← Finset.mul_sum, ← sum_mul, hn, one_mul] at h'
    linarith [sound s]
  refine (sum_le_sum (s := univ) (fun s _ => h s)).trans ?_
  rw [sum_add_distrib, sum_comm]
  have hc : ∑ j, ∑ s, w j * sc j s ≤ ∑ j, w j * ((2:ℝ)^k * (2*m+2)) := by
    apply sum_le_sum
    intro j _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (coding (a j) (b j) (msg j)) (hw j)
  rw [← sum_mul, hn, one_mul] at hc
  simp only [sum_const, card_univ, nsmul_eq_mul, Bits, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- Unconditional averaging of the masked estimate. The collision allowance
is charged only on the event of probability p. -/
theorem masked_transfer {k m e d p c u v : ℝ}
    (hk : 0 < k) (hp : 0 ≤ p) (hm : 1 ≤ m)
    (collision : c ≤ e + p * (m * (m-1) / (2*k)))
    (shadow : v ≤ k * (1-d)/2)
    (lower : k*p/2 ≤ u + v)
    (upper : u ≤ p * (2*m+2) + 2*k*c) :
    k*p/2 ≤ k*(1-d)/2 + 2*k*e + p * (m+1)^2 := by
  have hc := mul_le_mul_of_nonneg_left collision (show 0 ≤ 2*k by positivity)
  have hid : 2*k*(e + p*(m*(m-1)/(2*k))) = 2*k*e + p*(m*(m-1)) := by
    field_simp
  rw [hid] at hc
  linarith [mul_nonneg hp (sub_nonneg.mpr hm)]

theorem paired_transfer {k m e d p c u : ℝ}
    (hk : 0 < k) (hm : 1 ≤ m)
    (collision : c ≤ e + m * (m-1) / (4*k))
    (lower : k*d*p ≤ u)
    (upper : u ≤ 2*m+2 + 4*k*c) :
    k*d*p ≤ 4*k*e + (m+1)^2 := by
  have hc := mul_le_mul_of_nonneg_left collision (show 0 ≤ 4*k by positivity)
  have hid : 4*k*(e + m*(m-1)/(4*k)) = 4*k*e + m*(m-1) := by
    field_simp
  rw [hid] at hc
  linarith

theorem round_up (a b : ℝ) (_hb : 0 < b) (ha : 0 < a) (h : ∃ n : ℕ, a ≤ n * b) :
    ∃ n : ℕ, 0 < n ∧ a ≤ n * b ∧ n * b ≤ a + b := by
  classical
  let n := Nat.find h
  have he : a ≤ n*b := Nat.find_spec h
  have hn : 0 < n := by
    by_contra! hz
    have hz' : n = 0 := by omega
    rw [hz', Nat.cast_zero, zero_mul] at he
    linarith
  refine ⟨n, hn, he, ?_⟩
  have ht : ¬ a ≤ ((n-1 : ℕ) : ℝ)*b := Nat.find_min h (show n-1 < n by omega)
  rw [Nat.cast_sub hn, Nat.cast_one] at ht
  linarith

theorem moderate_power {d : ℝ} (hm : 0 < m) (hd : 0 < d) (hd' : d ≤ 1/2)
    {r : ℕ} (hr : 4*(m:ℝ)*d ≤ r) :
    (1/2:ℝ)^r ≤ (1-d)^m := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let x : ℝ := 1/(2*m)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    unfold x
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : (m:ℝ)*x = 1/2 := by unfold x; field_simp
  have h1 : 1/2 ≤ (1-x)^m := by
    have b := bern (-x) (by linarith) m
    rw [← sub_eq_add_neg] at b
    linarith
  have hrx : 2*d ≤ r*x := by
    linarith [mul_le_mul_of_nonneg_right hr hx.le,
      congrArg (fun z : ℝ => 4*d*z) he]
  have h2 : (1-x)^r ≤ 1-d := by
    have b := bern x (by linarith) r
    have lo : 1 ≤ (1-d)*(1+x)^r := by
      nlinarith [mul_le_mul_of_nonneg_left (show 1+2*d ≤ (1+x)^r by linarith)
        (show 0 ≤ 1-d by linarith)]
    have up : (1-x)^r*(1+x)^r ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    exact le_of_mul_le_mul_right (up.trans lo) (by positivity : 0 < (1+x)^r)
  calc
    _ ≤ ((1-x)^m)^r := pow_le_pow_left₀ (by norm_num) h1 r
    _ = ((1-x)^r)^m := by rw [← pow_mul, ← pow_mul, mul_comm m]
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (by linarith) _) h2 _

/-- Probability of an existential consistency event, one function for each
distance d. Monotonicity with independent blocks is recorded by `blocks`. -/
structure Profile (m : ℕ) (e d : ℝ) (p : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ p n
  prob : ∀ n, p n ≤ 1
  blocks : ∀ k r n, r*k ≤ n → p n ≤ p k ^ r
  pair : d * (1-d)^m ≤ 2*e
  paired : ∀ k : ℕ, 0 < k → k*d*p k ≤ 4*k*e + ((m:ℝ)+1)^2
  masked : ∀ k : ℕ, 0 < k → k*p k/2 ≤ k*(1-d)/2 + 2*k*e + p k*((m:ℝ)+1)^2

def halfSize (m : ℕ) : ℕ := 64 * m * (m+1)^2

variable {d e : ℝ} {p : ℕ → ℝ}

theorem large_distance (H : Profile m e d p) (hm : 0 < m)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hd : 1/2 ≤ d) (hd1 : d ≤ 1) (small : 32*e < d) :
    d * p (halfSize m) ≤ 2 * e := by
  let k := 32 * (m+1)^2
  have hk : 0 < k := by unfold k; positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hK : (k:ℝ) = 32*((m:ℝ)+1)^2 := by unfold k; push_cast; rfl
  have t := H.paired k hk
  have q := H.masked k hk
  have hp : p k ≤ 3/16 := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)*d from mul_pos hk' (by linarith))
    linarith [mul_lt_mul_of_pos_left small hk', mul_le_mul_of_nonneg_left hd hk'.le]
  have hb : p k ^ 2 ≤ max (1-d) e := by
    have hv : (15/32) * p k ≤ (1-d)/2 + 2*e := by
      apply le_of_mul_le_mul_left _ hk'
      linarith [congrArg (fun x : ℝ => x * p k) hK]
    have hv' : 3/16 * p k ≤ max (1-d) e := by
      linarith [le_max_left (1-d) e, le_max_right (1-d) e]
    exact (show p k ^ 2 ≤ 3/16 * p k by nlinarith [H.nonneg k]).trans hv'
  have hsize : (2*m)*k ≤ halfSize m := by unfold k halfSize; exact le_of_eq (by ring)
  have hprob := H.blocks k (2*m) (halfSize m) hsize
  rw [pow_mul] at hprob
  have hpow := hprob.trans (pow_le_pow_left₀ (sq_nonneg _) hb m)
  rcases le_total e (1-d) with hl|hl
  · rw [max_eq_left hl] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ d)).trans H.pair
  · rw [max_eq_right hl] at hpow
    have hh := hpow.trans (pow_le_of_le_one he he1 (Nat.ne_of_gt hm))
    nlinarith [H.nonneg (halfSize m)]

theorem moderate_distance (H : Profile m e d p) (hm : 0 < m)
    (hd : 0 < d) (hd' : d ≤ 1/2) (small : 32*e < d) (away : 1/2 < m*d) :
    d * p (halfSize m) ≤ 2*e := by
  have hr0 : ∃ n : ℕ, 4*(m:ℝ)*d ≤ (n:ℝ)*1 := by
    refine ⟨4*m, ?_⟩
    push_cast
    nlinarith
  obtain ⟨r, _, hr, hr'⟩ := round_up _ 1 (by norm_num) (by positivity) hr0
  rw [mul_one] at hr hr'
  have hM : (1:ℝ) ≤ ((m:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hk0 : ∃ n : ℕ, 4*((m:ℝ)+1)^2 ≤ n*d := by
    refine ⟨8*m*(m+1)^2, ?_⟩
    push_cast
    linarith [mul_lt_mul_of_pos_right away (by linarith : 0 < ((m:ℝ)+1)^2)]
  obtain ⟨k, hk, hk1, hk2⟩ := round_up _ d hd (by positivity) hk0
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hsize : r*k ≤ halfSize m := by
    have hr2 : (r:ℝ) ≤ 6*m*d := by linarith
    have hk3 : (k:ℝ)*d ≤ 5*((m:ℝ)+1)^2 := by linarith
    have hsize' : (r:ℝ)*k ≤ 64*m*((m:ℝ)+1)^2 := by
      linarith [mul_le_mul_of_nonneg_right hr2 hk'.le,
        mul_le_mul_of_nonneg_left hk3 (Nat.cast_nonneg (α := ℝ) m),
        show 0 ≤ (m:ℝ)*((m:ℝ)+1)^2 by positivity]
    unfold halfSize
    exact_mod_cast hsize'
  have hp : p k ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hk' hd)
    linarith [H.paired k hk, mul_lt_mul_of_pos_left small hk']
  have hh := (H.blocks k r (halfSize m) hsize).trans
    ((pow_le_pow_left₀ (H.nonneg k) hp r).trans (moderate_power hm hd hd' hr))
  exact (mul_le_mul_of_nonneg_left hh hd.le).trans H.pair

/-- Weak tail bound for each attained risk. No division by the benchmark. -/
theorem weak_tail (H : Profile m e d p) (hm : 0 < m)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    d * p (halfSize m) ≤ 32*e := by
  have htr := mul_le_mul_of_nonneg_left (H.prob (halfSize m)) hd
  by_cases ht : d ≤ 32*e
  · linarith
  have small := lt_of_not_ge ht
  by_cases ha : (m:ℝ)*d ≤ 1/2
  · have b := bern (-d) (by linarith) m
    rw [← sub_eq_add_neg] at b
    have hlow : 1/2 ≤ (1-d)^m := by linarith
    linarith [mul_le_mul_of_nonneg_left hlow hd, H.pair]
  have hh : d*p (halfSize m) ≤ 2*e := by
    rcases le_total (1/2) d with h|h
    · exact large_distance H hm he he1 h hd1 small
    · exact moderate_distance H hm (by linarith) h small (lt_of_not_ge ha)
  linarith

section Finite
variable {X : Type} [Fintype X]

def tail (w f : X → ℝ) (t : ℝ) := ∑ x, if t ≤ f x then w x else 0

theorem ordered_half (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (bound : ∀ x, f x * tail w f (f x) ≤ 32*e) :
    ∑ x, ∑ y, (if f x ≤ f y then w x * w y * f x else 0) ≤ 32*e := by
  calc
    _ = ∑ x, w x * (f x * tail w f (f x)) := by
      apply sum_congr rfl
      intro x _
      unfold tail
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      split <;> ring
    _ ≤ ∑ x, w x * (32*e) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (bound x) (hw x)
    _ = _ := by rw [← sum_mul, hn, one_mul]

/-- Two independent half-samples turn the weak comparison into an expectation. -/
theorem two_halves (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x) (bound : ∀ x, f x * tail w f (f x) ≤ 32*e)
    (L : X → X → ℝ) (left : ∀ x y, L x y ≤ f x) (right : ∀ x y, L x y ≤ f y) :
    ∑ x, ∑ y, w x * w y * L x y ≤ 64*e := by
  let g (x y : X) := if f x ≤ f y then w x * w y * f x else 0
  have h : ∑ x, ∑ y, g x y ≤ 32*e := ordered_half w f hw hn bound
  have h' : ∑ x, ∑ y, g y x ≤ 32*e := by rw [sum_comm]; exact h
  have hg (x y : X) : 0 ≤ g x y := by
    unfold g
    split
    · exact mul_nonneg (mul_nonneg (hw x) (hw y)) (hf x)
    · exact le_rfl
  calc
    _ ≤ ∑ x, ∑ y, (g x y + g y x) := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      rcases le_total (f x) (f y) with hxy|hyx
      · refine le_trans ?_ (le_add_of_nonneg_right (hg y x))
        simp only [g, if_pos hxy]
        exact mul_le_mul_of_nonneg_left (left x y) (mul_nonneg (hw x) (hw y))
      · refine le_trans ?_ (le_add_of_nonneg_left (hg x y))
        simp only [g, if_pos hyx, mul_comm (w y) (w x)]
        exact mul_le_mul_of_nonneg_left (right x y) (mul_nonneg (hw x) (hw y))
    _ ≤ _ := by simp only [sum_add_distrib]; linarith

theorem comparison (hm : 0 < m) (he : 0 ≤ e) (he1 : e ≤ 1)
    (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (profile : ∀ x, ∃ p, Profile m e (f x) p ∧ tail w f (f x) = p (halfSize m))
    (L : X → X → ℝ) (left : ∀ x y, L x y ≤ f x) (right : ∀ x y, L x y ≤ f y) :
    ∑ x, ∑ y, w x * w y * L x y ≤ 64*e := by
  apply two_halves w f hw hn hf _ L left right
  intro x
  obtain ⟨q, hq, eq⟩ := profile x
  rw [eq]
  exact weak_tail hq hm he he1 (hf x) (hf1 x)

end Finite

section Sampling

/-- Exact finite product probability of an identical transcript. -/
theorem transcript {X : Type} [Fintype X] (w : X → ℝ) (hn : ∑ x, w x = 1)
    (a b : X → Bool) (hd : ∑ x, (if a x = b x then 0 else w x) = d) (m : ℕ) :
    ∑ t : Fin m → X, (∏ i, if a (t i) = b (t i) then w (t i) else 0) = (1-d)^m := by
  have hs : ∑ x, (if a x = b x then w x else 0) = 1-d := by
    have he : (∑ x, if a x = b x then w x else 0) +
        (∑ x, if a x = b x then 0 else w x) = ∑ x, w x := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split <;> simp
    linarith
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : X) => if a x = b x then w x else 0)]
  simp only [hs, prod_const, card_univ, Fintype.card_fin]

/-- Split off a real test coordinate X. The other coordinates form Y.
For a fixed switch pattern the candidate depends on Y only. Whenever
any completion lies in the full event, the candidate has distance ≥ d. -/
theorem masked_coordinate {X Y : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (v : Y → ℝ) (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hn : ∑ y, v y = 1) (hd : d ≤ 1)
    (h : X → Bool) (g : Y → X → Bool) (F : Y → X → Bool)
    (far : ∀ y, (∃ x, F y x = true) →
      (∑ x, if g y x = h x then w x else 0) ≤ 1-d) :
    ∑ y, v y * (∑ x, if F y x = true ∧ g y x = h x then w x else 0) ≤ 1-d := by
  calc
    _ ≤ ∑ y, v y * (1-d) := by
      apply sum_le_sum
      intro y _
      apply mul_le_mul_of_nonneg_left _ (hv y)
      by_cases hy : ∃ x, F y x = true
      · refine le_trans ?_ (far y hy)
        apply sum_le_sum
        intro x _
        by_cases h1 : g y x = h x
        · rw [if_pos h1]
          split
          · exact le_rfl
          · exact hw x
        · simp [h1]
      · have hf : ∀ x, F y x ≠ true := fun x hx => hy ⟨x, hx⟩
        simpa [hf] using sub_nonneg.mpr hd
    _ = _ := by rw [← sum_mul, hn, one_mul]

/-- Average the certificate contributions of index tuples. On collisions
the event mass p is retained. On distinct indices only the mean e is used. -/
theorem gated_certificate {J : Type} [Fintype J]
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hn : ∑ j, w j = 1)
    (bad : J → Bool) (c : J → ℝ) {p b : ℝ} (he : 0 ≤ e) (hp : 0 ≤ p)
    (hit : ∀ j, bad j = true → c j ≤ p)
    (fresh : ∀ j, bad j = false → c j ≤ e)
    (rate : (∑ j, if bad j then w j else 0) ≤ b) :
    (∑ j, w j * c j) ≤ e + p * b := by
  calc
    _ ≤ ∑ j, (w j * e + p * (if bad j then w j else 0)) := by
      apply sum_le_sum
      intro j _
      cases hj : bad j with
      | false => simpa using mul_le_mul_of_nonneg_left (fresh j hj) (hw j)
      | true =>
        simp only [if_true]
        linarith [mul_le_mul_of_nonneg_left (hit j hj) (hw j), mul_nonneg (hw j) he]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hn, one_mul, ← Finset.mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left rate hp) _

/-- Combining a bounded empirical comparison with the two finite-pool
sampling errors. The bounds are pointwise in the fixed target. -/
theorem empirical_transfer {a b c u v : ℝ}
    (test : a ≤ b + u) (finite : b ≤ 64 * c) (cert : c ≤ e + v) :
    a ≤ 64 * e + u + 64 * v := by linarith

end Sampling
end ZeroSlack
#print axioms ZeroSlack.bern
#print axioms ZeroSlack.cost_switch
#print axioms ZeroSlack.cost_bound
#print axioms ZeroSlack.potential_sum
#print axioms ZeroSlack.potential_value
#print axioms ZeroSlack.coding
#print axioms ZeroSlack.pool
#print axioms ZeroSlack.masked_transfer
#print axioms ZeroSlack.paired_transfer
#print axioms ZeroSlack.round_up
#print axioms ZeroSlack.moderate_power
#print axioms ZeroSlack.large_distance
#print axioms ZeroSlack.moderate_distance
#print axioms ZeroSlack.weak_tail
#print axioms ZeroSlack.ordered_half
#print axioms ZeroSlack.two_halves
#print axioms ZeroSlack.comparison
#print axioms ZeroSlack.transcript
#print axioms ZeroSlack.masked_coordinate
#print axioms ZeroSlack.gated_certificate
#print axioms ZeroSlack.empirical_transfer
