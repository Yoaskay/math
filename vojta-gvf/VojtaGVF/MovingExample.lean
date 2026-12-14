module

public import VojtaGVF.PrimeExample
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.MovingExample
open Marked Sequences PrimeExample

/- The example after Theorem 3.1. We shift the index by one so all marks
are disjoint already at the first stage. -/

def a (n : ℕ) (i : Bool) : ℕ := if i then n + 1 else 1

def point (n : ℕ) (i : Bool) : ℚ := (a n i * powers n : ℕ)

/-- ∞, 0, a; the last mark moves in the second factor. -/
def marks (n : ℕ) : Marks ℚ (fun _ : Bool => Bool)
  | _, none => (0, 1)
  | _, some false => (1, 0)
  | i, some true => (1, -a n i)

lemma a_pos (n : ℕ) (i : Bool) : 0 < a n i := by cases i <;> simp [a]

lemma sep (n : ℕ) : Separated (marks n) := by
  rintro i (_|(_|_)) (_|(_|_)) h <;> simp_all [marks, delta, (a_pos n i).ne']

lemma reg (n : ℕ) : Regular (marks n) (point n) := by
  intro i j
  have ha : 0 < (a n i : ℚ) := by exact_mod_cast a_pos n i
  have hp : (1 : ℚ) < powers n := by exact_mod_cast positive n
  have hd := mul_lt_mul_of_pos_left hp ha
  rw [mul_one] at hd
  rcases j with _|(_|_)
  · simp [form, marks]
  · simp [form, marks, point, ha.ne', (zero_lt_one.trans hp).ne']
  · simpa [form, marks, point, sub_eq_add_neg] using (sub_pos.mpr hd).ne'

lemma little : Tendsto (fun n : ℕ => Real.log ↑(n+1 : ℕ) / scale n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).div_const (Real.log 2)
  simpa [Function.comp_def, div_mul_eq_div_div, scale, powers, Real.log_pow] using h

lemma tiny (i : Bool) : Tendsto (fun n => height (a n i : ℚ) / scale n) atTop (𝓝 0) := by
  cases i
  · simp [a]
  refine little.congr fun n => ?_
  rw [height_nat _ (a_pos n true)]
  rfl

lemma small_marks (i : Bool) (j : Option Bool) (b : Bool) :
    Tendsto (fun n => height (coeff (marks n i j) b) / scale n) atTop (𝓝 0) := by
  rcases j with _|(_|_) <;> cases b <;> simp [marks, coeff, height_neg, tiny]

theorem heights (i : Bool) :
    Tendsto (fun n => height (point n i) / scale n) atTop (𝓝 1) := by
  have h := (tiny i).add_const 1
  rw [zero_add] at h
  refine h.congr fun n => ?_
  have h' := Nat.one_pos.trans (positive n)
  have h0 : 0 < scale n := Real.log_pos (by exact_mod_cast positive n)
  rw [point, height_nat _ (Nat.mul_pos (a_pos n _) h'),height_nat _ (a_pos n _),Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.mpr (a_pos n _)).ne' (Nat.cast_pos.mpr h').ne',
    add_div, ← show scale n = Real.log (powers n) from rfl, div_self h0.ne']

theorem contacts (n : ℕ) (p : Nat.Primes) :
    hits (vp p) (marks n) (point n) ↔ p.val ∣ (n+1) * 2 * (powers n - 1) := by
  have zero (i) := incidence p (r := ↑(a n i * powers n)) (a := 1) (b := 0)
    isCoprime_one_left isCoprime_one_right (s := 1) one_ne_zero (t := 1) one_ne_zero
  have inf (i) := incidence p (r := ↑(a n i * powers n)) (a := 0) (b := 1)
    isCoprime_one_right isCoprime_one_right (s := 1) one_ne_zero (t := 1) one_ne_zero
  have last (i) := incidence p (r := ↑(a n i * powers n)) (a := 1) (b := -(a n i : ℤ))
    isCoprime_one_left isCoprime_one_right (s := 1) one_ne_zero (t := 1) one_ne_zero
  simp only [Int.cast_zero, Int.cast_one, one_mul, zero_mul, div_one, zero_add, add_zero,
    mul_one, Int.cast_neg, Int.cast_natCast, Int.natCast_dvd_natCast] at zero inf last
  have e (i) : (↑(a n i * powers n) : ℤ) + -↑(a n i) = ↑(a n i * (powers n - 1)) := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (positive n).le,Nat.cast_one,mul_sub,mul_one,sub_eq_add_neg]
  simp only [e, Int.natCast_dvd_natCast] at last
  have hp : p.val ∣ powers n ↔ p.val ∣ 2 :=
    ⟨p.property.dvd_of_dvd_pow,fun h => dvd_pow h (Nat.succ_ne_zero n)⟩
  have hd (i : Bool) (h : p.val ∣ a n i) : p.val ∣ n+1 := by
    cases i
    · exact (p.property.ne_one (Nat.eq_one_of_dvd_one h)).elim
    · exact h
  rw [p.property.dvd_mul, p.property.dvd_mul]
  constructor
  · rintro ⟨i,(_|(_|_)),h⟩
    · have h1 := (inf i).mp h
      exact (p.property.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp
        (show (p.val : ℤ) ∣ ((1:ℕ):ℤ) by simpa using h1)))).elim
    · exact .inl (((p.property.dvd_mul).mp ((zero i).mp h)).imp (hd i) hp.mp)
    · exact ((p.property.dvd_mul).mp ((last i).mp h)).imp_left fun ha => .inl (hd i ha)
  · rintro (h|h)
    · exact ⟨true, some false, (zero true).mpr
        (p.property.dvd_mul.mpr (h.imp_right hp.mpr))⟩
    · exact ⟨true, some true, (last true).mpr (dvd_mul_of_dvd_right h _)⟩

/-- Each prime contributes only once. This is the essential estimate for the counterexample. -/
theorem count_le (n : ℕ) :
    radical (marks n) (point n) ≤ Real.log ↑(n+1 : ℕ) + Real.log 2 + scale n := by
  let S := (primes_finite (reg n)).toFinset
  let N := (n+1) * 2 * (powers n - 1)
  have hd : (∏ p ∈ S, (p.val : ℤ)) ∣ (N : ℤ) := by
    refine Finset.prod_dvd_of_coprime (fun p _ q _ h => ?_) (fun p hp => ?_)
    · exact ((Nat.coprime_primes p.property q.property).mpr (fun e => h (Subtype.ext e))).isCoprime
    · exact Int.natCast_dvd_natCast.mpr ((contacts n p).mp
        ((primes_finite (reg n)).mem_toFinset.mp hp))
  rw [← Nat.cast_prod,Int.natCast_dvd_natCast] at hd
  have hn : 0 < N := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt (positive n))
  have hl := (Nat.le_of_dvd hn hd).trans
    (show N ≤ (n+1) * 2 * powers n from Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have he (p : Nat.Primes) : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property.pos
  have h := Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos (fun p _ => p.property.pos)))
    (Nat.cast_le (α := ℝ) |>.mpr hl)
  have hv : (0:ℝ) < powers n := Nat.cast_pos.mpr (Nat.one_pos.trans (positive n))
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (he i).ne'), Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, Real.log_mul (by positivity) hv.ne', Real.log_mul (by positivity) (by norm_num)] at h
  rw [radical_eq (reg n)]
  exact h

private lemma bool_iff {R E : Type} [Field R] [Field E] [Algebra R E] (f : Bool → E) :
    AlgebraicIndependent R f ↔ Transcendental R (f false) ∧
      Transcendental (Algebra.adjoin R ({f false} : Set E)) (f true) := by
  let g (o : Option Unit) := o.elim (f true) (fun _ => f false)
  have he : AlgebraicIndependent R f ↔ AlgebraicIndependent R g := by
    constructor
    · intro h
      convert h.comp (fun o : Option Unit => o.elim true (fun _ => false))
        (by rintro (_|_) (_|_) <;> simp) using 1
      funext o
      cases o <;> rfl
    · intro h
      convert h.comp (fun b : Bool => if b then none else some ())
        (by rintro (_|_) (_|_) <;> simp) using 1
      funext b
      cases b <;> rfl
  rw [he,AlgebraicIndependent.option_iff,algebraicIndependent_singleton_iff (),Set.range_const]

variable {u : Ultrafilter ℕ}

def c (u : Ultrafilter ℕ) : Q u := Ultrafield.mk fun n => (a n true : ℚ)

lemma relation (u : Ultrafilter ℕ) :
    values u point true = values u point false * c u := by
  unfold values c
  rw [← map_mul]
  exact Ultrafield.mk_eq_mk.mpr (Eventually.of_forall fun n => by
    simp [point,a,mul_comm])

lemma c_trans (hu : (u : Filter ℕ) ≤ atTop) : Transcendental ℚ (c u) := by
  intro h
  obtain ⟨b,hb⟩ := rat_relativelyClosed h
  let d : ℚ →+* (ℕ → ℚ) := RingHom.pi fun _ => RingHom.id _
  let m : (ℕ → ℚ) →+* Q u := Ultrafield.mk
  rw [← (show m.comp d = algebraMap ℚ (Q u) from RingHom.ext_rat _ _)] at hb
  have he : ∀ᶠ n in u, b = (a n true : ℚ) := Ultrafield.mk_eq_mk.mp hb
  have ht : Tendsto (fun n => (a n true : ℚ)) u atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).mono_left hu
  obtain ⟨_,hn,hm⟩ := (he.and (ht.eventually_gt_atTop b)).exists
  exact hm.ne hn

/-- Independence holds over ℚ, but fails over the small field. The proof
uses the relation directly, independently of the joint inequality. -/
theorem fields (hu : (u : Filter ℕ) ≤ atTop) :
    AlgebraicIndependent ℚ (values u point) ∧
    ¬AlgebraicIndependent (k (growth.mono_left hu)) (values u point) := by
  let K := k (growth.mono_left hu)
  let x := values u point false
  have hc : c u ∈ K := mk_mem_small.mpr ((tiny true).mono_left hu)
  have hx : Transcendental K x := by
    intro h
    have h0 := mk_mem_small.mp (small_relativelyClosed (growth.mono_left hu) h)
    exact one_ne_zero (tendsto_nhds_unique ((heights false).mono_left hu) h0)
  have hp : AlgebraicIndependent ℚ (fun i : Bool => if i then c u else x) := by
    have h₁ : AlgebraicIndependent ℚ (fun _ : Unit => c u) :=
      (algebraicIndependent_singleton_iff ()).mpr (c_trans hu)
    have h₂ : AlgebraicIndependent K (fun _ : Unit => x) :=
      (algebraicIndependent_singleton_iff ()).mpr hx
    let : IsScalarTower ℚ K (Q u) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    have h := h₁.sumElim_of_tower (by rintro _ ⟨i,rfl⟩; exact ⟨⟨c u,hc⟩, rfl⟩) h₂
    convert h.comp (fun b : Bool => if b then Sum.inr () else Sum.inl ())
      (by rintro (_|_) (_|_) <;> simp) using 1
    funext i
    cases i <;> rfl
  rw [bool_iff] at hp
  rw [bool_iff,bool_iff,relation]
  have hA (R : Type) [Field R] [Algebra R (Q u)] :
      IsAlgebraic (Algebra.adjoin R ({x} : Set (Q u))) x :=
    isAlgebraic_algebraMap (A := Q u)
      (⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩ : Algebra.adjoin R ({x} : Set (Q u)))
  refine ⟨⟨hp.1,fun h => hp.2 (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hx.ne_zero)
    (hA ℚ) h)⟩,fun h => h.2 ((hA K).mul ?_)⟩
  let A := Algebra.adjoin K ({x} : Set (Q u))
  exact isAlgebraic_algebraMap (A := Q u) (algebraMap K A ⟨c u,hc⟩)

theorem failure (hu : (u : Filter ℕ) ≤ atTop) : ¬JointBound u scale marks point := by
  rintro ⟨_,h,r,hh,hr,hle⟩
  have he (i) := tendsto_nhds_unique (hh i) ((heights i).mono_left hu)
  have h2 : (2:ℝ) ≤ r := by
    norm_num [weighted,Fintype.sum_bool,he] at hle
    linarith
  have h1 := ((little.add (growth.const_div_atTop (Real.log 2))).add_const 1).mono_left hu
  rw [zero_add,zero_add] at h1
  have hle' : r ≤ 1 := le_of_tendsto_of_tendsto' hr h1 fun n => by
    have h0 : 0 < scale n := Real.log_pos (by exact_mod_cast positive n)
    simpa [add_div,div_self h0.ne'] using div_le_div_of_nonneg_right (count_le n) h0.le
  linarith

/-- Theorem 3.1 with precisely the weaker independence condition is false. -/
theorem counterexample (hu : (u : Filter ℕ) ≤ atTop) :
    Tendsto scale u atTop ∧
    (∀ i, ∃ C, ∀ᶠ n in u, height (point n i) ≤ C * scale n) ∧
    AlgebraicIndependent ℚ (values u point) ∧
    (∀ i j b, Tiny u scale (fun n => coeff (marks n i j) b)) ∧
    (∀ᶠ n in u, Separated (marks n) ∧ Regular (marks n) (point n)) ∧
    ¬JointBound u scale marks point := by
  refine ⟨growth.mono_left hu,fun i => ⟨2,?_⟩,(fields hu).1,
    fun i j b => (small_marks i j b).mono_left hu,Eventually.of_forall fun n => ⟨sep n,reg n⟩,
    failure hu⟩
  filter_upwards [((heights i).mono_left hu).eventually_lt_const (by norm_num : (1:ℝ) < 2),
    (growth.mono_left hu).eventually_gt_atTop 0] with n hn hp
  exact ((div_lt_iff₀ hp).mp hn).le

end VojtaGVF.MovingExample
