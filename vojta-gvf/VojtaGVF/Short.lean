module

public import VojtaGVF.MovingLine
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Function Filter Topology Module
open scoped Matrix
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.Short
open MovingLine Projective

variable {I J : Type} [Fintype I] [Fintype J]

section LocalLattice
/-- The rational Euler congruence. Equivalently, pz is integral
and pz ≡ c θ mod p in all coordinates for a *single* c. -/
def Congruent (w : FinPlace ℚ) (e : I → ℤ) (z : I → ℚ) : Prop :=
  ∃ c : ℤ, ∀ i, w.abv (z i - c * ((e i : ℚ) / w.resPrime.val)) ≤ 1

variable {w : FinPlace ℚ} {e : I → ℤ} {z z' : I → ℚ}

lemma int_le (w : FinPlace ℚ) (a : ℤ) : w.abv (a : ℚ) ≤ 1 :=
  w.isNonarchimedean.apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _)

lemma nat_le (w : FinPlace ℚ) (a : ℕ) : w.abv (a : ℚ) ≤ 1 :=
  w.isNonarchimedean.apply_natCast_le_one (map_zero_le _ 1) (map_one _)

omit [Fintype I] in
lemma Congruent.integral (h : ∀ i, w.abv (z i) ≤ 1) : Congruent w e z :=
  ⟨0,fun i => by simpa using h i⟩

omit [Fintype I] in
lemma Congruent.add (h : Congruent w e z) (h' : Congruent w e z') :
    Congruent w e (z + z') := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨a+b,fun i => ?_⟩
  rw [Pi.add_apply,Int.cast_add,add_mul,add_sub_add_comm]
  exact (w.isNonarchimedean _ _).trans (max_le (ha _) (hb _))

omit [Fintype I] in
lemma Congruent.mul (h : Congruent w e z) (n : ℤ) : Congruent w e ((n : ℚ) • z) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨n*c,fun i => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_assoc,← mul_sub,map_mul]
  exact (mul_le_of_le_one_left (w.abv.nonneg _) (int_le _ _)).trans (hc _)

omit [Fintype I] in
lemma Congruent.mod_p (h : Congruent w e z) :
    ∃ c : ℤ, ∀ i, w.abv (w.resPrime.val * z i) ≤ 1 ∧
      w.abv (w.resPrime.val * z i - c * (e i : ℚ)) ≤ (w.resPrime.val : ℝ)⁻¹ := by
  have hp : (w.resPrime.val : ℚ) ≠ 0 := by exact_mod_cast w.resPrime.property.ne_zero
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun i => ?_⟩
  have he : w.abv (w.resPrime.val * z i - c * (e i : ℚ)) ≤ w.abv w.resPrime.val := by
    have eq : (w.resPrime.val : ℚ) * z i - c * e i =
        w.resPrime.val * (z i - c * ((e i : ℚ) / w.resPrime.val)) := by field_simp
    rw [eq,map_mul]
    exact mul_le_of_le_one_right (w.abv.nonneg _) (hc i)
  refine ⟨?_,he.trans_eq w.abv_resPrime⟩
  rw [← sub_add_cancel ((w.resPrime.val : ℚ) * z i) (c * (e i : ℚ))]
  exact (w.isNonarchimedean _ _).trans (max_le (he.trans (nat_le _ _)) (by
    rw [map_mul]; exact (mul_le_of_le_one_left (w.abv.nonneg _) (int_le _ _)).trans (int_le _ _)))

lemma unit_nat (w : FinPlace ℚ) {n : ℕ} (hn : ¬ w.resPrime.val ∣ n) :
    w.abv (n : ℚ) = 1 := by
  apply (nat_le w n).eq_or_lt.resolve_right
  intro h
  have hd := (w.intCast_mem (n : ℤ)).mp ((w.abv_lt_one_iff _).mp (by simpa using h))
  exact hn (by exact_mod_cast hd)

lemma clearing (t : I → ℚ) : ∃ d : ℕ, d ≠ 0 ∧
    ∀ (w : FinPlace ℚ) i, w.abv (d * t i) ≤ 1 := by
  refine ⟨∏ i, (t i).den,Finset.prod_ne_zero_iff.mpr (fun i _ => (t i).den_ne_zero),fun w i => ?_⟩
  obtain ⟨l,he⟩ := Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ i)
  rw [he,Nat.cast_mul,mul_comm _ (l : ℚ),mul_assoc,Rat.den_mul_eq_num,map_mul]
  exact (mul_le_of_le_one_left (w.abv.nonneg _) (nat_le _ _)).trans (int_le _ _)

/-- Clear the other places by a multiplier which is a unit at w. -/
lemma clearing_away (w : FinPlace ℚ) (t : I → ℚ) : ∃ d : ℕ, w.abv (d : ℚ) = 1 ∧
    ∀ (v : FinPlace ℚ), v ≠ w → ∀ i, v.abv (d * t i) ≤ 1 := by
  obtain ⟨b,hb,h⟩ := clearing t
  obtain ⟨a,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb w.resPrime.val
    w.resPrime.property.ne_one
  refine ⟨d,unit_nat w hd,fun v hv i => ?_⟩
  have hu := unit_nat v (n := w.resPrime.val) (fun h' => hv
    (FinPlace.rat_resPrime_injective (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq v.resPrime.property w.resPrime.property).mp h'))))
  have h' := h v i
  rwa [he,Nat.cast_mul,Nat.cast_pow,mul_assoc,map_mul,map_pow,hu,one_pow,one_mul] at h'

end LocalLattice

section DualLattice
variable (A : J → Matrix I I ℚ) (s : FinPlace ℚ → J) (e : FinPlace ℚ → I → ℤ)

def realVec (z : I → ℚ) (i : I) : ℝ := z i

def Good (x : I → ℚ) : Prop :=
  ∀ w, Congruent w (e w) (A (s w) *ᵥ x)

/-- Rational tangent vectors with the prescribed simultaneous congruence
at every prime, in the frame selected at infinity. -/
def lattice : Submodule ℤ (I → ℝ) where
  carrier := {z | ∃ x, Good A s e x ∧ z = realVec x}
  zero_mem' := ⟨0,fun w => Congruent.integral (by simp), by ext; simp [realVec]⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,fun w => by rw [Matrix.mulVec_add]; exact (hx w).add (hy w),by ext; simp [realVec]⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    refine ⟨(c : ℚ) • x,fun w => ?_,?_⟩
    · rw [Matrix.mulVec_smul]
      exact (hx w).mul c
    · ext
      simp [realVec,← Int.cast_smul_eq_zsmul ℝ]

def Dual (y : I → ℝ) : Prop :=
  ∀ z ∈ lattice A s e, ∃ n : ℤ, y ⬝ᵥ z = n

variable {A s e}

omit [Fintype I] in
lemma real_mul (x : I → ℚ) (a : ℕ) :
    realVec ((a : ℚ) • x) = (a : ℝ) • realVec x := by
  ext
  simp [realVec]

/-- Every real vector testing integrally on the group is rational. -/
theorem rational_dual {y : I → ℝ} (hy : Dual A s e y) : ∃ a, y = realVec a := by
  classical
  suffices h : ∀ i, ∃ z : ℚ, y i = z by
    choose a ha using h
    exact ⟨a,funext ha⟩
  intro i
  let t : I → ℚ := Pi.single i 1
  obtain ⟨d,hd,h⟩ := clearing fun k : J × I => (A k.1 *ᵥ t) k.2
  have g : Good A s e ((d : ℚ) • t) := by
    intro w
    rw [Matrix.mulVec_smul]
    exact Congruent.integral fun j => h w (s w,j)
  obtain ⟨m,hm⟩ := hy _ ⟨_,g,rfl⟩
  have eq : realVec t = Pi.single i 1 := by
    ext k
    simp [realVec,t,Pi.single_apply,apply_ite]
  rw [real_mul,eq,dotProduct_smul,dotProduct_single_one,smul_eq_mul] at hm
  refine ⟨(m : ℚ) / d,?_⟩
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,eq_div_iff (by exact_mod_cast hd),mul_comm]
  exact hm

/-- A single congruence suffices when testing at one prime. -/
theorem test_dual {a t : I → ℚ} (ha : Dual A s e (realVec a)) (w : FinPlace ℚ)
    (h : Congruent w (e w) (A (s w) *ᵥ t)) : w.abv (a ⬝ᵥ t) ≤ 1 := by
  obtain ⟨d,hd,he⟩ := clearing_away w (fun k : J × I => (A k.1 *ᵥ t) k.2)
  have g : Good A s e ((d : ℚ) • t) := by
    intro v
    rw [Matrix.mulVec_smul]
    by_cases hv : v = w
    · subst v
      simpa using h.mul (d : ℤ)
    exact Congruent.integral fun j => he v hv (s v,j)
  obtain ⟨n,hn⟩ := ha _ ⟨_,g,rfl⟩
  have eq : d * (a ⬝ᵥ t) = (n : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    rw [← smul_eq_mul,← dotProduct_smul]
    simpa [dotProduct,realVec] using hn
  have hu := int_le w n
  rwa [← eq,map_mul,hd,one_mul] at hu

/-- Dual lattice conditions, including the extra factor of p in the
single direction seen by the residue pairing. -/
theorem dual_constraints [DecidableEq I] {a : I → ℚ}
    (ha : Dual A s e (realVec a)) (w : FinPlace ℚ) {M : Matrix I I ℚ}
    (hM : A (s w) * Mᵀ = 1) :
    (∀ i, w.abv ((M *ᵥ a) i) ≤ 1) ∧
      w.abv (residue (e w) (M *ᵥ a)) ≤ w.abv w.resPrime.val := by
  have h (z) (hz : Congruent w (e w) z) : w.abv ((M *ᵥ a) ⬝ᵥ z) ≤ 1 := by
    rw [← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec]
    apply test_dual ha
    rw [Matrix.mulVec_mulVec,hM,Matrix.one_mulVec]
    exact hz
  constructor
  · intro i
    rw [← dotProduct_single_one (M *ᵥ a) i]
    apply h _ (Congruent.integral _)
    intro k
    simp only [Pi.single_apply]
    split <;> simp
  · have hp := w.abv.pos (Nat.cast_ne_zero.mpr w.resPrime.property.ne_zero)
    let r i := (e w i : ℚ) / w.resPrime.val
    have hr : Congruent w (e w) r := ⟨1,by simp [r]⟩
    have he : (M *ᵥ a) ⬝ᵥ r = residue (e w) (M *ᵥ a) / w.resPrime.val := by
      simp only [dotProduct,residue,r,Finset.sum_div,mul_div_assoc]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_div_assoc,mul_comm (↑_ : ℚ),mul_div_assoc]
    have h' := h _ hr
    rwa [he,map_div₀,div_le_one hp] at h'

end DualLattice

section Minimum
def arch : Place ℚ := .inf default

def tangent (s : Place ℚ → J) (P C : J → Matrix I I ℚ) (j : J) :=
  (P (s arch) * C j)ᵀ

def euler (s : Place ℚ → J) (X : J → I → ℚ) (w : FinPlace ℚ) :=
  order (.fin w) ∘ X (s (.fin w))

def Group (s : Place ℚ → J) (P C : J → Matrix I I ℚ) (X : J → I → ℚ) :=
  lattice (tangent s P C) (s ∘ Place.fin) (euler s X)

variable {X : J → I → ℚ} {P C : J → Matrix I I ℚ} {s : Place ℚ → J}

omit [Fintype J] in
lemma nonpos (w : FinPlace ℚ) (x : I → ℚ) {q : I → ℚ} (hq : q ≠ 0)
    (h : ∀ i, w.abv (q i) ≤ 1)
    (he : w.abv (residue (order (.fin w) ∘ x) q) ≤ w.abv w.resPrime.val) :
    logMax w.abv q + fee w.place x q ≤ 0 := by
  have : Nonempty I := (Function.ne_iff.mp hq).nonempty
  change Real.log (normMax w.abv q) + _ ≤ _
  unfold fee
  split
  next hd =>
    have hw : w.e = 1 := (mul_eq_one.mp (show w.deg = 1 from w.place.rat_deg)).1
    have hr := Real.log_le_log (pos w.abv hq) (hd.2.symm.trans_le he)
    rw [w.abv_resPrime,Real.log_inv] at hr
    change _ + Real.log (w.resPrime.val : ℝ) / w.e ≤ _
    rw [hw,Nat.cast_one,div_one]
    linarith only [hr]
  · rw [add_zero]
    exact Real.log_nonpos (pos w.abv hq).le (ciSup_le h)

lemma finite_fee (hx : ∀ j i, X j i ≠ 0) (s : Place ℚ → J) (q : J → I → ℚ) :
    HasFiniteSupport fun w => fee w (X (s w)) (q (s w)) := by
  refine eventually_cofinite.mp ?_
  filter_upwards [eventually_cofinite.mpr (finiteSupport_penalty hx s)] with w hw
  exact le_antisymm ((fee_le ..).trans_eq hw) (fee_nonneg ..)

lemma sum_le (hx : ∀ j i, X j i ≠ 0) {q : J → I → ℚ} (hq : ∀ j, q j ≠ 0)
    (h : ∀ w : FinPlace ℚ, (∀ i, w.abv (q (s (.fin w)) i) ≤ 1) ∧
      w.abv (residue (euler s X w) (q (s (.fin w)))) ≤ w.abv w.resPrime.val) :
    count s X q - lineDegree s q ≤ logMax arch.abv (q (s arch)) := by
  have hf := finite_log q s
  have hg := finite_fee hx s q
  unfold lineDegree count
  rw [sub_neg_eq_add,add_comm,← finsum_add_distrib hf hg]
  have hu : HasFiniteSupport fun w => logMax w.abv (q (s w)) + fee w (X (s w)) (q (s w)) :=
    hf.add hg
  rw [Place.finsum_split hu,Fintype.sum_unique]
  have hz : fee arch (X (s arch)) (q (s arch)) = 0 := by unfold fee; split <;> rfl
  change logMax arch.abv (q (s arch)) + fee arch (X (s arch)) (q (s arch)) + _ ≤ _
  rw [hz,add_zero,add_le_iff_nonpos_right]
  rw [← neg_nonneg,← finsum_neg_distrib]
  exact finsum_nonneg fun w => neg_nonneg.mpr (nonpos w _ (hq _) (h w).1 (h w).2)

variable [DecidableEq I] (hP : ∀ j, C j * P j = 1)

include hP in
/-- There is no nonzero short dual vector. This needs only the upper
bound at finite places, so no primitivity of a shortest vector is needed. -/
theorem minimum (hx : ∀ j i, X j i ≠ 0) {R : ℝ}
    (hl : ∀ r : I → ℚ, r ≠ 0 → lineDegree s (transform P r) ≤ count s X (transform P r) + R)
    {y : I → ℝ} (hy : y ≠ 0) (h : ∀ z ∈ Group s P C X, ∃ n : ℤ, y ⬝ᵥ z = n) :
    ∃ i, Real.exp (-R) ≤ |y i| := by
  obtain ⟨a,rfl⟩ := rational_dual h
  let r := C (s arch) *ᵥ a
  have hpc := fun j => mul_eq_one_comm.mp (hP j)
  have he : transform P r (s arch) = a := by
    unfold r
    rw [transform,Matrix.mulVec_mulVec,hpc,Matrix.one_mulVec]
  have hr : r ≠ 0 := by
    rintro hz
    rw [hz,transform,Matrix.mulVec_zero] at he
    exact hy (by ext; simp [realVec,← he])
  have hu : count s X (transform P r) - lineDegree s (transform P r) ≤
      logMax arch.abv (transform P r (s arch)) := by
    refine sum_le hx (frame_ne hP hr) fun w => ?_
    let j := s (.fin w)
    have hm : tangent s P C j * (P j * C (s arch))ᵀ = 1 := by
      rw [tangent,← Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (C (s arch)),
        hP,one_mul,hpc,Matrix.transpose_one]
    have t := dual_constraints (A := tangent s P C) (s := s ∘ Place.fin)
      (e := euler s X) h w (M := P j * C (s arch)) hm
    rw [← Matrix.mulVec_mulVec] at t
    exact t
  have : Nonempty I := (Function.ne_iff.mp hr).nonempty
  have hp := pos arch.abv (frame_ne hP hr (s arch))
  rw [he] at hp
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => arch.abv (a i))
  have hb : -R ≤ logMax arch.abv a := by rw [← he]; linarith only [hu,hl r hr]
  have hl' := Real.exp_le_exp.mpr hb
  rw [logMax,← hi,Real.exp_log (hi.symm ▸ hp : 0 < arch.abv (a i))] at hl'
  refine ⟨i,hl'.trans_eq ?_⟩
  change (default : NumberField.InfinitePlace ℚ) (a i) = |(a i : ℝ)|
  simp

end Minimum

section TransferBasis
local notation "d" => (Fintype.card I : ℝ)

/-- Independent by strict diagonal dominance, also for the empty frame. -/
private lemma independent [DecidableEq I] {b : I → I → ℚ} {B : ℝ} (hb : 0 ≤ B)
    (hpos : Nonempty I → 0 < B)
    (h : ∀ i, ‖realVec (b i) - Pi.single i ((d + 1) * B)‖ ≤ B) :
    LinearIndependent ℚ b := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  by_contra hne
  have : Nonempty I := ⟨k⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => |(g i : ℝ)|) Finset.univ_nonempty
  have hp := (abs_pos.mpr (show (g k : ℝ) ≠ 0 by exact_mod_cast hne)).trans_le
    (hj k (Finset.mem_univ _))
  let S := (d+1)*B
  have hs : 0 ≤ S := mul_nonneg (by positivity) hb
  have hz : ∑ i, (g i : ℝ) * realVec (b i) j = 0 := by
    have hh := congrArg (fun r : I → ℚ => (r j : ℝ)) hg
    simpa [realVec,Finset.sum_apply] using hh
  have he : ∑ i, (g i : ℝ) * (realVec (b i) - Pi.single i S : I → ℝ) j = -(g j * S) := by
    simp [Pi.single_apply,mul_sub,Finset.sum_sub_distrib,hz]
  have hl : |-(g j * S)| ≤ d * (|(g j : ℝ)| * B) := by
    rw [← he,← nsmul_eq_mul,← Finset.card_univ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_)
    rw [abs_mul]
    refine mul_le_mul (hj i hi) ?_ (abs_nonneg _) hp.le
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (h i)
  rw [abs_neg,abs_mul,abs_of_nonneg hs] at hl
  dsimp [S] at hl
  linarith only [hl,mul_pos hp (hpos this)]

omit [Fintype J] in
/-- The polynomial-loss transference theorem from OAI is enough. The
only dual obstruction of sup norm ≤ T has to be zero. -/
theorem transfer (A : J → Matrix I I ℚ) (s : FinPlace ℚ → J) (e : FinPlace ℚ → I → ℤ)
    (T : ℝ) (ht : 0 < T)
    (h : ∀ y, (∀ i, |y i| ≤ T) → Dual A s e y → y = 0) :
    ∃ b : Basis I ℚ (I → ℚ), ∀ i, Good A s e (b i) ∧
      ∀ k, |(b i k : ℝ)| ≤ (d + 2) * (d ^ 2 / T) := by
  classical
  let := TransferLaws.assemblyStep
  let B := d ^ 2 / T
  have hb : 0 ≤ B := div_nonneg (sq_nonneg _) ht.le
  let S := (d + 1) * B
  have hs : 0 ≤ S := mul_nonneg (by positivity) hb
  have hex (i : I) : ∃ v, Good A s e v ∧ ‖realVec v - Pi.single i S‖ ≤ B := by
    obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := TransferLaws.real (lattice A s e) (Pi.single i S) T ht (by
      intro y hy ho
      exact ⟨0,by rw [h y hy ho]; simp⟩)
    exact ⟨v,hv,he⟩
  choose b h₁ h₂ using hex
  have hi := independent (b := b) hb (fun hn => div_pos
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _) ht) h₂
  refine ⟨basisOfPiSpaceOfLinearIndependent hi,?_⟩
  rw [coe_basisOfPiSpaceOfLinearIndependent]
  intro i
  refine ⟨h₁ i,fun k => ?_⟩
  have hm : ‖(Pi.single i S : I → ℝ)‖ ≤ S := by
    apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro j
    rw [Pi.single_apply]
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg hs]
    · rwa [norm_zero]
  have he := (norm_le_pi_norm (realVec (b i)) k).trans
    ((norm_le_norm_sub_add _ _).trans (add_le_add (h₂ i) hm))
  rw [Real.norm_eq_abs] at he
  exact he.trans_eq (by change B + (d+1)*B = (d+2)*B; ring)

end TransferBasis

section Short
local notation "d" => (Fintype.card I : ℝ)

/-- Coordinates are in the chart selected at infinity. At a finite
place, tangent changes to the selected dual frame. The same c works for
all coordinates. At excluded primes integrality is imposed instead. -/
def Vectors (s : Place ℚ → J) (P C : J → Matrix I I ℚ) (X : J → I → ℚ)
    (S : Finset (FinPlace ℚ)) (b : Basis I ℚ (I → ℚ)) : Prop :=
  ∀ i (w : FinPlace ℚ),
    let z := tangent s P C (s (.fin w)) *ᵥ b i
    (w ∈ S → ∀ k, w.abv (z k) ≤ 1) ∧
    (w ∉ S → ∃ c : ℤ, ∀ k, w.abv (w.resPrime.val * z k) ≤ 1 ∧
      w.abv (w.resPrime.val * z k - c * (euler s X w k : ℚ)) ≤ (w.resPrime.val : ℝ)⁻¹)

def multiple (S : Finset (FinPlace ℚ)) := ∏ w ∈ S, w.resPrime.val

omit [Fintype I] in
private lemma at_excluded {w : FinPlace ℚ} {z : I → ℚ} {e : I → ℤ}
    (h : Congruent w e z) {S : Finset (FinPlace ℚ)} (hw : w ∈ S) (k : I) :
    w.abv ((multiple S : ℚ) * z k) ≤ 1 := by
  obtain ⟨_,hc⟩ := h.mod_p
  obtain ⟨l,he⟩ := Finset.dvd_prod_of_mem (fun v : FinPlace ℚ => v.resPrime.val) hw
  rw [multiple,he,Nat.cast_mul,mul_comm _ (l : ℚ),mul_assoc,map_mul]
  exact (mul_le_of_le_one_left (w.abv.nonneg _) (nat_le _ _)).trans (hc k).1

theorem stage [DecidableEq I] {P C : J → Matrix I I ℚ} {X : J → I → ℚ}
    {s : Place ℚ → J} (hP : ∀ j, C j * P j = 1) (hx : ∀ j i, X j i ≠ 0)
    {R : ℝ} (hr : 0 < R)
    (hl : ∀ r : I → ℚ, r ≠ 0 → lineDegree s (transform P r) ≤ count s X (transform P r) + R)
    (S : Finset (FinPlace ℚ)) :
    ∃ b : Basis I ℚ (I → ℚ), Vectors s P C X S b ∧
      ∀ i k, |(b i k : ℝ)| ≤ multiple S * (d + 2) * d ^ 2 * Real.exp (2 * R) := by
  obtain ⟨b,hb⟩ := transfer (tangent s P C) (s ∘ Place.fin) (euler s X)
    (Real.exp (-(2 * R))) (Real.exp_pos _) (by
      intro y hy h
      by_contra he
      obtain ⟨i,hi⟩ := minimum hP hx hl he h
      exact (Real.exp_lt_exp.mpr (show -(2*R) < -R by linarith)).not_ge (hi.trans (hy i)))
  have hD : multiple S ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => w.resPrime.property.ne_zero
  let g := LinearEquiv.smulOfNeZero ℚ (I → ℚ) (multiple S : ℚ) (by exact_mod_cast hD)
  have hg (i) : b.map g i = (multiple S : ℚ) • b i := rfl
  refine ⟨b.map g,fun i w => ?_,fun i k => ?_⟩
  · dsimp only
    rw [hg,Matrix.mulVec_smul]
    refine ⟨fun hw k => at_excluded ((hb i).1 w) hw k,fun _ => ?_⟩
    have h := ((hb i).1 w).mul (multiple S)
    rw [Int.cast_natCast] at h
    exact h.mod_p
  · rw [hg,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,Rat.cast_natCast,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ((hb i).2 k) (Nat.cast_nonneg _)).trans_eq ?_
    rw [Real.exp_neg,div_inv_eq_mul]
    ring

open Adelic KaehlerDifferential
variable {ι K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
  {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)
  (B : Basis I K Ω[K⁄ℚ]) {x : J → I → K} {X : J → I → ι → ℚ}
  (D : J → Basis I K Ω[K⁄ℚ]) (ψ : K →+* Global.L (Rational ι) hh)
  {P : ι → J → Matrix I I ℚ}

/-- The rational short-basis theorem in logarithmic coordinates. -/
theorem rational [Nonempty J]
    (hd : ∀ j i, D j i = dlog ℚ (x j i)) (hx : ∀ j i, x j i ≠ 0)
    (hP : Represents hh B D ψ P)
    (hX : ∀ j i, Ultrafield.mk (X j i) = (ψ (x j i)).val)
    (S : Finset (FinPlace ℚ)) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in u, ∀ s : Place ℚ → J,
      ∃ b : Basis I ℚ (I → ℚ), Vectors s (P n) (back hh B D ψ n) (atIndex X n) S b ∧
        ∀ i k, |(b i k : ℝ)| ≤ Real.exp (ε * H n) := by
  classical
  have h₄ : 0 < ε / 4 := by positivity
  let c := (multiple S : ℝ) * (d + 2) * d ^ 2
  have hn : ∀ᶠ n in u, ∀ j i, X j i n ≠ 0 :=
    eventually_all.mpr fun j => eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp (by
      rw [hX]
      exact (map_ne_zero (Ultrafield.bddHeight hh).subtype).mpr ((map_ne_zero ψ).mpr (hx j i)))
  filter_upwards [uniform hh B D ψ hd hx hP hX h₄,inverse hh B D ψ hP,hn,
    hh.eventually (eventually_gt_atTop 0),hh.eventually (eventually_gt_atTop (c / (ε/4)))]
    with n hl hi h₀ h₁ h₂ s
  obtain ⟨b,hb,he⟩ := stage hi (X := atIndex X n) h₀ (mul_pos h₄ h₁) (hl s) S
  refine ⟨b,hb,fun i k => (he i k).trans ?_⟩
  have hc : c ≤ Real.exp (2 * (ε/4 * H n)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [(div_lt_iff₀ h₄).mp h₂, mul_pos h₄ h₁]
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Short

section SlowBasis
variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} (hh : Tendsto H u atTop)

include hh in
/-- Convert separate eventual estimates into a single family with
sublinear log size. No countable intersection of large sets is used. -/
theorem slow {Y : ι → Type} [∀ i, Nonempty (Y i)] (ok : ∀ i, ℝ → Y i → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u, ∃ b, ok n (ε * H n) b) :
    ∃ (f : ι → ℝ) (b : ∀ i, Y i), (∀ᶠ n in u, 0 ≤ f n ∧ ok n (f n) (b n)) ∧
      Tendsto (fun n => f n / H n) u (𝓝 0) := by
  classical
  let S (n) := {r | 0 ≤ r ∧ ∃ b, ok n r b}
  have step (n) : ∃ (r : ℝ) (b : Y n), (S n).Nonempty →
      0 ≤ r ∧ ok n r b ∧ ∀ v ∈ S n, r < v + 1 := by
    by_cases hn : (S n).Nonempty
    · obtain ⟨r,⟨hr,b,hb⟩,he⟩ := exists_lt_of_csInf_lt hn (lt_add_one _)
      exact ⟨r,b,fun _ => ⟨hr,hb,fun _ hv => he.trans_le (by
        gcongr; exact csInf_le ⟨0,fun _ ht => ht.1⟩ hv)⟩⟩
    · exact ⟨0,Classical.arbitrary _,fun h' => (hn h').elim⟩
  choose f b hf using step
  have ev (ε : ℝ) (hp : 0 < ε) : ∀ᶠ n in u,
      0 ≤ f n ∧ ok n (f n) (b n) ∧ f n < ε * H n + 1 := by
    filter_upwards [h ε hp,hh.eventually (eventually_gt_atTop 0)] with n hn hpos
    have hv : ε * H n ∈ S n := ⟨(mul_pos hp hpos).le,hn⟩
    obtain ⟨hr,hb,he⟩ := hf n ⟨_,hv⟩
    exact ⟨hr,hb,he _ hv⟩
  have hv := ev 1 one_pos
  refine ⟨f,b,hv.mono (fun _ h => ⟨h.1,h.2.1⟩),tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro c hc
    filter_upwards [hv,hh.eventually (eventually_gt_atTop 0)] with n hn hp
    exact hc.trans_le (div_nonneg hn.1 hp.le)
  · intro c hc
    have hx := half_pos hc
    filter_upwards [ev _ hx,hh.eventually (eventually_gt_atTop (1 / (c/2))),
      hh.eventually (eventually_gt_atTop 0)] with n hn hh' hp
    rw [div_lt_iff₀ hp]
    linarith only [(div_lt_iff₀ hx).mp hh',hn.2.2]

open Adelic KaehlerDifferential
variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
  (B : Basis I K Ω[K⁄ℚ]) {x : J → I → K} {X : J → I → ι → ℚ}
  (D : J → Basis I K Ω[K⁄ℚ]) (ψ : K →+* Global.L (Rational ι) hh)
  {P : ι → J → Matrix I I ℚ}

theorem sequence [Nonempty J]
    (hd : ∀ j i, D j i = dlog ℚ (x j i)) (hx : ∀ j i, x j i ≠ 0)
    (hP : Represents hh B D ψ P)
    (hX : ∀ j i, Ultrafield.mk (X j i) = (ψ (x j i)).val)
    (S : Finset (FinPlace ℚ)) (s : ι → Place ℚ → J) :
    ∃ (f : ι → ℝ) (b : ι → Basis I ℚ (I → ℚ)),
      (∀ᶠ n in u, 0 ≤ f n ∧
        Vectors (s n) (P n) (back hh B D ψ n) (atIndex X n) S (b n) ∧
        ∀ i k, |(b n i k : ℝ)| ≤ Real.exp (f n)) ∧
      Tendsto (fun n => f n / H n) u (𝓝 0) := by
  have : Nonempty (Basis I ℚ (I → ℚ)) := ⟨Pi.basisFun ℚ I⟩
  exact slow hh (Y := fun _ => Basis I ℚ (I → ℚ)) (fun n t b =>
    Vectors (s n) (P n) (back hh B D ψ n) (atIndex X n) S b ∧
      ∀ i k, |(b i k : ℝ)| ≤ Real.exp t) fun _ hp =>
        (rational hh B D ψ hd hx hP hX S hp).mono fun n hn => hn (s n)

end SlowBasis

end VojtaGVF.Short
