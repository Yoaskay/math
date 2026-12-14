module

public import VojtaGVF.Avoid
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalParameters
public import OAI.NumberTheory.Vojta.Unbounded.Switch.SpecializationPrecision
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith

section PrimeIndex
namespace VojtaGVF.Marked

/-- The finite places of ℚ, indexed by the usual rational primes. -/
def primeEquiv : FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective FinPlace.resPrime ⟨FinPlace.rat_resPrime_injective, by
    intro p
    let : Fact (Nat.Prime p.val) := ⟨p.property⟩
    obtain ⟨v,hv⟩ := Classical.ofNonempty (α := PPlace ℚ p.val)
    exact ⟨v, Subtype.ext hv⟩⟩

def vp (p : Nat.Primes) : AbsoluteValue ℚ ℝ := (primeEquiv.symm p).abv

end VojtaGVF.Marked

end PrimeIndex

section CRT
open Filter Topology
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF.CRT
open Marked Sequences

variable {J : Type} [Fintype J] {S : Finset Nat.Primes}

/-- The finite part of the local coefficient budget in §4. -/
theorem finite_cost (S : Finset Nat.Primes) (q : ℚ) :
    ∑ p ∈ S, Real.log (max 1 (vp p q)) ≤ height q := by
  classical
  let f (w : Place ℚ) := Real.log (max 1 (w.abv q))
  have hf : Function.HasFiniteSupport f := by
    have h : ∀ᶠ w : Place ℚ in cofinite, f w = 0 := by
      filter_upwards [Place.eventually_le_one q] with w hw
      simp [f,max_eq_left hw]
    simpa [Function.HasFiniteSupport,Function.support,eventually_cofinite] using h
  let j : Nat.Primes ↪ Place ℚ :=
    ⟨Place.fin ∘ primeEquiv.symm,Place.fin_injective.comp primeEquiv.symm.injective⟩
  have h := (show Summable f from summable_of_hasFiniteSupport hf).sum_le_tsum (S.map j)
    (fun w _ => Real.log_nonneg (le_max_left _ _))
  rw [Finset.sum_map, tsum_eq_finsum hf] at h
  refine h.trans_eq ?_
  rw [height,affineHeight_eq (Set.finite_range _),Place.logHeight_eq _ (Set.finite_range _)]
  refine finsum_congr fun w => ?_
  rw [Place.rat_weight,one_mul]
  let g (i : Option Unit) := w.abv (i.elim 1 (fun _ => q))
  refine congrArg Real.log (le_antisymm (max_le ?_ ?_) (ciSup_le ?_))
  · simpa [g] using le_ciSup (Set.finite_range g).bddAbove none
  · exact le_ciSup (Set.finite_range g).bddAbove (some ())
  · rintro (_|_) <;> simp

def two : Nat.Primes := ⟨2,Nat.prime_two⟩

def width (S : Finset Nat.Primes) := ∑ p ∈ S, Real.log p.val

def budget (S : Finset Nat.Primes) (c : J → ℚ) (L : ℝ) :=
  width S + (∑ j, height (c j)) + L

/-- Choosing a strictly bigger power costs at most one extra log p at each
prime. At 2 we include an archimedean threshold L before rounding. -/
theorem moduli (hS : two ∈ S) {q : Nat.Primes → ℝ} (hq : ∀ p, 0 ≤ q p)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ m : Nat.Primes → ℕ, (∀ p, q p < m p * Real.log p.val) ∧
    L < Real.log ↑(∏ p ∈ S, p.val ^ m p) ∧
    Real.log ↑(∏ p ∈ S, p.val ^ m p) ≤ width S + (∑ p ∈ S, q p) + L := by
  let cost (p : Nat.Primes) := q p + if p = two then L else 0
  let m (p : Nat.Primes) := ⌊cost p / Real.log p.val⌋₊ + 1
  have hc (p) : q p ≤ cost p := le_add_of_nonneg_right
    (by split <;> first | exact hL | exact le_rfl)
  have hp (p : Nat.Primes) : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have hlo (p) : cost p < m p * Real.log p.val := by
    rw [← div_lt_iff₀ (hp p), show (m p:ℝ) = _ + 1 from Nat.cast_succ _]
    exact Nat.lt_floor_add_one _
  have hhi (p) : m p * Real.log p.val ≤ Real.log p.val + cost p := by
    have hn := (hq p).trans (hc p)
    have h := (le_div_iff₀ (hp p)).mp (Nat.floor_le (div_nonneg hn (hp p).le))
    rw [show (m p:ℝ) = _ + 1 from Nat.cast_succ _,add_mul,one_mul,add_comm]
    exact add_le_add_right h _
  refine ⟨m, fun p => (hc p).trans_lt (hlo p), ?_⟩
  have he : Real.log ↑(∏ p ∈ S, p.val ^ m p) =
      ∑ p ∈ S, m p * Real.log p.val := by
    rw [Nat.cast_prod, Real.log_prod (fun p _ => by exact_mod_cast pow_ne_zero _ p.property.ne_zero)]
    simp only [Nat.cast_pow, Real.log_pow]
  rw [he]
  constructor
  · have hn : L ≤ cost two := by simp [cost, hq]
    exact (hn.trans_lt (hlo two)).trans_le (Finset.single_le_sum
      (fun p _ => mul_nonneg (Nat.cast_nonneg _) (hp p).le) hS)
  · refine (Finset.sum_le_sum (fun p _ => hhi p)).trans ?_
    simp only [cost,Finset.sum_add_distrib,Finset.sum_ite_eq',hS,ite_true,width,add_assoc,le_refl]

/-- Successive representatives of the CRT class in [M, 2M), [2M, 3M), … -/
lemma progression (S : Finset Nat.Primes) (τ m : Nat.Primes → ℕ) :
    let M := ∏ p ∈ S, p.val ^ m p
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i, M ≤ f i ∧ f i < (i+2) * M ∧
      ∀ p ∈ S, f i ≡ τ p [MOD p.val ^ m p] := by
  intro M
  let P (p : Nat.Primes) := p.val ^ m p
  have hne (p) (_ : p ∈ S) : P p ≠ 0 := pow_ne_zero _ p.property.ne_zero
  have pp : (S : Set Nat.Primes).Pairwise (Function.onFun Nat.Coprime P) := by
    intro p _ q _ hpq
    exact (((Nat.coprime_primes p.property q.property).mpr (fun e => hpq (Subtype.ext e))).pow_left
      _).pow_right _
  let r := Nat.chineseRemainderOfFinset τ P S hne pp
  have hr : r.val < M := Nat.chineseRemainderOfFinset_lt_prod _ _ hne pp
  refine ⟨fun i => (i+1)*M + r.val, fun i j he => ?_,fun i => ⟨?_,?_,fun p hp => ?_⟩⟩
  · exact Nat.succ.inj (mul_right_cancel₀ (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hr))
      (Nat.add_right_cancel he))
  · exact (Nat.le_mul_of_pos_left M (Nat.succ_pos i)).trans (Nat.le_add_right _ _)
  · rw [Nat.succ_mul (i+1)]
    exact Nat.add_lt_add_left hr _
  · simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem P hp) (i+1))).add (r.property p hp)

/-- Simultaneous estimates, including the *sum* of the local losses. -/
structure Fits (S : Finset Nat.Primes) (τ : Nat.Primes → ℕ) (c : J → ℚ) (L δ : ℝ) (t : ℚ) :
    Prop where
  integral : ∃ n : ℕ, t = n
  gt : 1 < t
  large : L < Real.log (t:ℝ)
  close : ∀ p ∈ S, vp p (t - τ p) < 1
  strict : ∀ p ∈ S, ∀ j, vp p (c j) * vp p (t - τ p) < 1
  loss : Real.log (t:ℝ) + ∑ p ∈ S, Real.log (vp p (t - τ p)) ≤ δ
  size : height t ≤ budget S c L + δ

lemma padic_bound (p : Nat.Primes) (m t b : ℕ) (h : t ≡ b [MOD p.val ^ m]) :
    vp p ((t:ℚ) - b) ≤ ((p.val : ℝ) ^ m)⁻¹ := by
  obtain ⟨k,hk⟩ := h.symm.dvd
  have he : (t:ℚ) - b = (p.val:ℚ) ^ m * k := by exact_mod_cast hk
  have hp : vp p (p.val : ℚ) = (p.val:ℝ)⁻¹ := by
    simpa [vp,show (primeEquiv.symm p).resPrime = p from primeEquiv.apply_symm_apply p]
      using (primeEquiv.symm p).abv_resPrime
  rw [he,map_mul,map_pow,hp,inv_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    simpa [vp] using (primeEquiv.symm p).abv_le_one (k : NumberField.RingOfIntegers ℚ))

/-- The candidate set depends only on a nonnegative log precision at
each finite place and one extra lower bound at the infinite place. -/
structure Match (S : Finset Nat.Primes) (τ : Nat.Primes → ℕ) (q : Nat.Primes → ℝ)
    (L δ : ℝ) (t : ℚ) : Prop where
  integral : ∃ n : ℕ, t = n
  gt : 1 < t
  large : L < Real.log (t:ℝ)
  close : ∀ p ∈ S, vp p (t - τ p) < Real.exp (-q p)
  loss : Real.log (t:ℝ) + ∑ p ∈ S, Real.log (vp p (t - τ p)) ≤ δ
  size : height t ≤ width S + (∑ p ∈ S, q p) + L + δ

lemma fit {τ m : Nat.Primes → ℕ} (hτ : ∀ p, τ p ≤ 1) {q : Nat.Primes → ℝ}
    {L δ : ℝ} (hL : 0 ≤ L) (hc : ∀ p, q p < m p * Real.log p.val)
    (hM : L < Real.log ↑(∏ p ∈ S, p.val ^ m p))
    (hb : Real.log ↑(∏ p ∈ S, p.val ^ m p) ≤ width S + (∑ p ∈ S, q p) + L)
    {t : ℕ} (ht : (∏ p ∈ S, p.val ^ m p) ≤ t)
    (hu : (t : ℝ) ≤ ↑(∏ p ∈ S, p.val ^ m p) * Real.exp δ)
    (he : ∀ p ∈ S, t ≡ τ p [MOD p.val ^ m p]) : Match S τ q L δ t := by
  let M := ∏ p ∈ S, p.val ^ m p
  have h0 : (0:ℝ) < M := Nat.cast_pos.mpr
    (Finset.prod_pos fun p _ => pow_pos p.property.pos _)
  have ht' : L < Real.log (t : ℝ) :=
    hM.trans_le (Real.log_le_log h0 (Nat.cast_le.mpr ht))
  have hp : (1:ℝ) < t := (Real.log_pos_iff (Nat.cast_nonneg _)).mp (hL.trans_lt ht')
  have hq' : (1:ℚ) < t := by exact_mod_cast hp
  have hl : Real.log (t:ℝ) ≤ Real.log (M:ℝ) + δ := by
    rw [← Real.log_exp δ, ← Real.log_mul h0.ne' (Real.exp_pos _).ne']
    exact Real.log_le_log (zero_lt_one.trans hp) hu
  have hn (p : Nat.Primes) : 0 < (p.val : ℝ) ^ m p :=
    pow_pos (Nat.cast_pos.mpr p.property.pos) _
  refine ⟨⟨t,rfl⟩,hq',by simpa using ht',fun p h => ?_,?_,?_⟩
  · refine (padic_bound _ _ _ _ (he p h)).trans_lt ?_
    rw [Real.exp_neg,inv_lt_inv₀ (hn p) (Real.exp_pos _),← Real.lt_log_iff_exp_lt (hn p),
      Real.log_pow]
    exact hc p
  · have hi (p) (h : p ∈ S) :
        Real.log (vp p ((t:ℚ) - τ p)) ≤ -Real.log ((p.val:ℝ) ^ m p) := by
      rw [← Real.log_inv]
      exact Real.log_le_log ((vp p).pos (sub_ne_zero.mpr
        (((show (τ p:ℚ) ≤ 1 by exact_mod_cast hτ p).trans_lt hq').ne'))) (padic_bound _ _ _ _ (he p h))
    have hs := Finset.sum_le_sum hi
    rw [Finset.sum_neg_distrib, ← Real.log_prod (fun p _ => (hn p).ne')] at hs
    simp only [M, Nat.cast_prod,Nat.cast_pow] at hl
    rw [Rat.cast_natCast]
    linarith
  · have h := height_intCast ℚ (t:ℤ)
    rw [Int.cast_natCast,Int.norm_natCast,max_eq_right hp.le] at h
    rw [h]
    exact hl.trans (add_le_add_left hb _)

/-- A single ordinary finite set at each stage. -/
theorem precision_candidates (hS : two ∈ S) {τ : Nat.Primes → ℕ} (hτ : ∀ p, τ p ≤ 1)
    {q : Nat.Primes → ℝ} (hq : ∀ p, 0 ≤ q p) {L δ : ℝ} (hL : 0 ≤ L) (hδ : Real.log 4 ≤ δ) :
    ∃ A : Finset ℚ, Real.exp (δ/2) ≤ A.card ∧ ∀ t ∈ A, Match S τ q L δ t := by
  obtain ⟨m,hc,hM,hb⟩ := moduli hS hq hL
  obtain ⟨f,hf,he⟩ := progression S τ m
  let x := Real.exp (δ/2)
  have hi : Function.Injective (fun i => (f i : ℚ)) :=
    fun _ _ h => hf (Nat.cast_injective h)
  refine ⟨(Finset.range ⌈x⌉₊).image (fun i => (f i : ℚ)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hi,Finset.card_range]
    exact Nat.le_ceil _
  intro t ht
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hl,hu,h⟩ := he i
  refine fit hτ hL hc hM hb hl ?_ h
  have hp : 2 ≤ x := by
    rw [show x = Real.exp (δ/2) from rfl,← Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)]
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hδ
    linarith
  have hix := Nat.lt_ceil.mp (Finset.mem_range.mp hi)
  have hle : ((i+2:ℕ):ℝ) ≤ Real.exp δ := by
    have hx : x*x = Real.exp δ := by rw [← Real.exp_add, add_halves]
    rw [← hx, Nat.cast_add,Nat.cast_ofNat]
    nlinarith
  refine (Nat.cast_le.mpr hu.le).trans ?_
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)

/-- Specialize the precision to the local coefficients of normalized
rational functions. The global bound is their sum of heights. -/
theorem candidates (hS : two ∈ S) {τ : Nat.Primes → ℕ} (hτ : ∀ p, τ p ≤ 1)
    (c : J → ℚ) {L δ : ℝ} (hL : 0 ≤ L) (hδ : Real.log 4 ≤ δ) :
    ∃ A : Finset ℚ, Real.exp (δ/2) ≤ A.card ∧ ∀ t ∈ A, Fits S τ c L δ t := by
  let q (p : Nat.Primes) := ∑ j, Real.log (max 1 (vp p (c j)))
  have hc (p : Nat.Primes) (j : J) : 0 ≤ Real.log (max 1 (vp p (c j))) :=
    Real.log_nonneg (le_max_left _ _)
  have hq (p) : 0 ≤ q p := Finset.sum_nonneg (fun j _ => hc p j)
  obtain ⟨A,ha,h⟩ := precision_candidates hS hτ hq hL hδ
  refine ⟨A,ha,fun t ht => ?_⟩
  have ht' := h _ ht
  refine ⟨ht'.integral,ht'.gt,ht'.large,fun p hp => (ht'.close p hp).trans_le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hq p))),fun p hp j => ?_,ht'.loss,ht'.size.trans ?_⟩
  · have h : vp p (c j) ≤ Real.exp (q p) :=
      (le_max_right 1 _).trans ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr
        (Finset.single_le_sum (fun i _ => hc p i) (Finset.mem_univ j))))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h ((vp p).nonneg _))
    simpa only [← Real.exp_add,add_neg_cancel,Real.exp_zero] using
      mul_lt_mul_of_pos_left (ht'.close p hp) (Real.exp_pos (q p))
  · unfold budget q
    rw [Finset.sum_comm (s := S) (t := Finset.univ)]
    gcongr with j
    exact finite_cost S (c j)

end VojtaGVF.CRT

end CRT

section PrecisionChoice
open Filter Real
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Switch
namespace VojtaGVF.Switching
open Marked CRT Sequences

/-- The fibre of the switch construction used here is always over ℚ. -/
def arch : Place ℚ := Place.inf default

def place (p : Nat.Primes) : Place ℚ := Place.fin (primeEquiv.symm p)

private lemma place_injective : Function.Injective place :=
  Place.fin_injective.comp primeEquiv.symm.injective

private lemma place_eq (w : FinPlace ℚ) : place (primeEquiv w) = Place.fin w := by
  simp [place]

private lemma inf_eq (w : NumberField.InfinitePlace ℚ) : Place.inf w = arch :=
  congrArg _ (Subsingleton.elim _ _)

private lemma value_arch (r : ℚ) : arch.abv r = |(r:ℝ)| := by
  change (default : NumberField.InfinitePlace ℚ) r = _
  simp

private def primes (S : Finset (Place ℚ)) := S.preimage place place_injective.injOn

variable {S : Finset (Place ℚ)} {q : Place ℚ → ℝ} {δ : ℝ}

private lemma split_sum (h : arch ∈ S) (f : Place ℚ → ℝ) :
    ∑ v ∈ S, v.weight * f v = f arch + ∑ p ∈ primes S, f (place p) := by
  classical
  simp only [Place.rat_weight,one_mul]
  rw [← Finset.add_sum_erase _ _ h]
  congr 1
  symm
  refine Finset.sum_bij (fun p _ => place p) (fun p hp => ?_)
      (fun _ _ _ _ e => place_injective e) ?_ (fun _ _ => rfl)
  · exact Finset.mem_erase.mpr ⟨by simp [place,arch], Finset.mem_preimage.mp hp⟩
  · rintro (w|w) hw
    · exact ((Finset.mem_erase.mp hw).1 (inf_eq w)).elim
    · refine ⟨primeEquiv w,Finset.mem_preimage.mpr ?_, place_eq w⟩
      rw [place_eq]
      exact (Finset.mem_erase.mp hw).2

private lemma cost_eq (h : arch ∈ S) :
    ∑ v ∈ S, v.weight * ArithmeticJacobian.step v = width (primes S) := by
  rw [split_sum h, show ArithmeticJacobian.step arch = 0 from rfl,zero_add]
  apply Finset.sum_congr rfl
  intro p _
  let w := primeEquiv.symm p
  have hw : w.e = 1 := (mul_eq_one.mp (show w.deg = 1 from w.place.rat_deg)).1
  change Real.log (w.resPrime.val : ℝ) / w.e = _
  rw [hw,show w.resPrime = p from primeEquiv.apply_symm_apply _,Nat.cast_one,div_one]

private lemma state_nat (b : Bool) : state b = (b.toNat : ℚ) := by cases b <;> simp

/-- The signed logarithmic cost includes the value at infinity. In
particular no extra copy of the width is spent on the switch. -/
theorem parameters (h : arch ∈ S) (h₂ : place two ∈ S) (τ : Place ℚ → Bool)
    (hq : ∀ v, 0 ≤ q v) (hδ : log 4 ≤ δ) :
    ∃ A : Finset ℚ, exp (δ/2) ≤ A.card ∧ ∀ t ∈ A, Parameter S arch τ q δ t ∧
      height t ≤ (∑ v ∈ S, v.weight * ArithmeticJacobian.step v) +
        (∑ v ∈ S, v.weight * q v) + δ := by
  obtain ⟨A,hA,hT⟩ := precision_candidates
    (show two ∈ primes S from Finset.mem_preimage.mpr h₂)
    (fun p => Bool.toNat_le (τ (place p))) (fun p => hq (place p)) (hq arch) hδ
  refine ⟨A,hA,fun t ht => ?_⟩
  have ht' := hT t ht
  have hpos : (0:ℝ) < t := by exact_mod_cast zero_lt_one.trans ht'.gt
  have hs (b : Bool) : 0 < t - state b := by
    cases b <;> simp [ht'.gt, zero_lt_one.trans ht'.gt, sub_pos]
  refine ⟨⟨?_,fun b => (hs b).ne',?_,?_,?_⟩,?_⟩
  · rintro (w|w) hw
    · exact (hw rfl).elim
    · obtain ⟨n,rfl⟩ := ht'.integral
      change w.abv (n:ℚ) ≤ 1
      simpa using w.abv_le_one (n : NumberField.RingOfIntegers ℚ)
  · rintro (w|w) hv hn
    · exact (hn (inf_eq w)).elim
    · rw [← place_eq w] at hv ⊢
      rw [state_nat]
      exact (ht'.close _ (Finset.mem_preimage.mpr hv)).le
  · rw [map_inv₀,value_arch,abs_of_pos hpos,exp_neg]
    exact le_of_lt (inv_lt_inv₀ hpos (exp_pos _)|>.mpr ((lt_log_iff_exp_lt hpos).mp ht'.large))
  · rw [split_sum h]
    refine (add_le_add ?_ ?_).trans ht'.loss
    · rw [value_arch,abs_of_pos (Rat.cast_pos.mpr (hs _))]
      apply log_le_log (Rat.cast_pos.mpr (hs _))
      rw [Rat.cast_sub]
      cases τ arch <;> simp
    · exact le_of_eq (Finset.sum_congr rfl fun p _ => by rw [state_nat]; rfl)
  · rw [cost_eq h,split_sum h]
    exact ht'.size.trans_eq (by ring)

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)

abbrev stage : Stage where
  ι := ι
  F := fun _ => ℚ
  H := H
  u := u
  tends := hh

/-- Removing a growing initial segment of any countable list still
leaves exponentially many admissible candidates. This lets us impose
both the existing interpolation lemmas' cocountable condition and the
manuscript's stronger transcendence over k(x). -/
theorem avoid_countable [Fintype I] (x : I → Q u) {P : ι → ℚ → Prop}
    {G : (stage hh).K → Prop} (hG : ∀ᶠ t in cocountable, G t) {η C : ℝ} (he : 0 < η)
    (ha : ∀ᶠ n in u, ∃ A : Finset ℚ, exp (η * H n / 2) ≤ A.card ∧
      ∀ t ∈ A, P n t ∧ height t ≤ C * H n) :
    ∃ t, G t ∧ Transcendental (IntermediateField.adjoin (k hh) (Set.range x))
      ((stage hh).inc t : Q u) ∧ ∀ᶠ n in u, P n ((stage hh).ev t n) := by
  classical
  let s := stage hh
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp (mem_cocountable.mp hG)
  let r n := exp (η / 4 * H n)
  have er : Tendsto r u atTop := tendsto_exp_atTop.comp (hh.const_mul_atTop (by positivity))
  let L (n : ι) := (Finset.range ⌊r n⌋₊).image (fun m => (s.ev (f m) n : ℚ))
  let ok (n : ι) := 2 ≤ r n ∧ ∃ A : Finset ℚ, exp (η * H n / 2) ≤ A.card ∧
    ∀ t ∈ A, P n t ∧ height t ≤ C * H n
  have ho : ∀ᶠ n in u, ok n := (er.eventually (eventually_ge_atTop 2)).and ha
  have avail (n) : ∃ A : Finset ℚ, r n ≤ A.card ∧
      (ok n → ∀ t ∈ A, (P n t ∧ height t ≤ C * H n) ∧ t ∉ L n) := by
    by_cases h : ok n
    · obtain ⟨hr,A,hA,h'⟩ := h
      refine ⟨A \ L n, ?_,fun _ t ht =>
        ⟨h' _ (Finset.mem_sdiff.mp ht).1, (Finset.mem_sdiff.mp ht).2⟩⟩
      have hL : ((L n).card : ℝ) ≤ r n := (Nat.cast_le.mpr
        (Finset.card_image_le.trans_eq (Finset.card_range _))).trans
          (Nat.floor_le (exp_pos _).le)
      have hb : (A.card : ℝ) ≤ (A \ L n).card + ((L n).card : ℝ) := by
        exact_mod_cast Finset.card_le_card_sdiff_add_card
      rw [show exp (η * H n / 2) = r n * r n from by
        unfold r; rw [← exp_add]; congr 1; ring] at hA
      nlinarith
    · refine ⟨(Finset.range ⌈r n⌉₊).image (Nat.cast : ℕ → ℚ),?_,fun ho => (h ho).elim⟩
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.le_ceil _
  choose A hA hgood using avail
  obtain ⟨a,hm,hb,ht⟩ := Avoid.transcendental x hh (by positivity : 0 < η/4) hA
    ⟨C,ho.mono fun n hn t he => (hgood n hn t he).1.2⟩
  obtain ⟨t,heq⟩ := s.inc_range.mpr (Ultrafield.mem_bddHeight.mp hb)
  have he' := (s.ev_eq _ _).mpr heq
  refine ⟨t,?_,heq.symm ▸ ht,?_⟩
  · by_contra hg
    obtain ⟨m,rfl⟩ := hf hg
    obtain ⟨n,hn,he,h⟩ := (ho.and (he'.and
      ((tendsto_nat_floor_atTop.comp er).eventually (eventually_gt_atTop m)))).exists
    exact (hgood _ hn _ (hm n)).2 (Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr h,he⟩)
  · filter_upwards [ho,he'] with n hn he
    rw [he]
    exact (hgood n hn _ (hm n)).1.1

/-- The CRT parameter with a prescribed state at every place. The
infinite state is used in the signed cost, whereas the interpolation at
that place approaches infinity. -/
theorem generic [Finite I] {x : I → (stage hh).K} {S : ι → Finset (Place ℚ)}
    (hS : Stage.Admissible (s := stage hh) x S) (τ : ι → Place ℚ → Bool)
    {q : ι → Place ℚ → ℝ} (hq : Stage.Precision (s := stage hh) S q)
    {η : ℝ} (he : 0 < η) {G : (stage hh).K → Prop} (hG : ∀ᶠ t in cocountable, G t) :
    ∃ t, G t ∧ Transcendental (IntermediateField.adjoin (k hh)
      (Set.range (fun i => ((stage hh).inc (x i) : Q u)))) ((stage hh).inc t : Q u) ∧
      ∀ᶠ n in u, Parameter (S n) arch (τ n) (q n) (η * H n) ((stage hh).ev t n) := by
  let := Fintype.ofFinite I
  obtain ⟨B,hB⟩ := hS.small
  obtain ⟨C,hC⟩ := hq.small
  apply avoid_countable hh (fun i => (stage hh).inc (x i)) (C := B+C+η) hG he
  filter_upwards [hS.exhaust arch.base,hS.exhaust (place two).base,hB,hC,
    (hh.const_mul_atTop he).eventually (eventually_ge_atTop (log 4))] with n hi hp hb hc hn
  obtain ⟨A,hA,hT⟩ := parameters (hi arch rfl) (hp _ rfl) (τ n) (hq.nonneg n) hn
  refine ⟨A,hA, fun t ht => ⟨(hT _ ht).1,(hT _ ht).2.trans ?_⟩⟩
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add hb hc) le_rfl

end VojtaGVF.Switching

end PrecisionChoice
