module

public import VojtaGVF.Primes
public import VojtaGVF.LineDegree
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

@[expose] public section
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.PrimeExample

section PrimeExample
open Marked Sequences

def boundary : Marks ℚ (fun _ : Unit => Unit) :=
  fun _ i => i.elim (0,1) (fun _ => (1,0))

def count (n : ℕ) : ℝ := radical boundary (fun _ => (n:ℚ))

lemma hit (n : ℕ) (p : Nat.Primes) :
    hits (vp p) boundary (fun _ => (n:ℚ)) ↔ p.val ∣ n := by
  have ha := incidence p (r := n) (a := 1) (b := 0)
    isCoprime_one_left isCoprime_one_right (s := 1) one_ne_zero (t := 1) one_ne_zero
  have hb := incidence p (r := n) (a := 0) (b := 1)
    isCoprime_one_right isCoprime_one_right (s := 1) one_ne_zero (t := 1) one_ne_zero
  simp only [Int.cast_zero, Int.cast_one, one_mul, zero_mul, div_one, zero_add, add_zero,
    Int.cast_natCast, Int.natCast_dvd_natCast] at ha hb
  constructor
  · rintro ⟨_,(_|_),h⟩
    · have hn := hb.mp h
      exact (p.property.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp
        (show (p.val:ℤ) ∣ ((1:ℕ):ℤ) by simpa using hn)))).elim
    exact ha.mp h
  · exact fun h => ⟨(), some (), ha.mpr h⟩

lemma count_power (p : Nat.Primes) (k : ℕ) (hk : k ≠ 0) :
    count (p.val ^ k) = Real.log p.val := by
  have h : Regular boundary (fun _ => ((p.val ^ k : ℕ) : ℚ)) := by
    have hn := p.property.pos
    rintro _ (_|_) <;> simp [form,boundary, hn.ne']
  have he : (primes_finite h).toFinset = {p} := by
    ext q
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hit, Finset.mem_singleton]
    refine ⟨fun hq => Subtype.ext (((Nat.dvd_prime p.property).mp
      (q.property.dvd_of_dvd_pow hq)).resolve_left q.property.ne_one), ?_⟩
    rintro rfl
    exact dvd_pow_self _ hk
  rw [count,radical_eq h,he,Finset.sum_singleton]

lemma height_nat (n : ℕ) (h : 1 ≤ n) : height (n:ℚ) = Real.log n := by
  have h' : (1:ℝ) ≤ n := by exact_mod_cast h
  simpa only [Int.cast_natCast, Int.norm_natCast, max_eq_right h'] using height_intCast ℚ (n:ℤ)

def powers (n : ℕ) := 2 ^ (n+1)
def scale (n : ℕ) := Real.log (powers n)

lemma positive (n : ℕ) : 1 < powers n := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.succ_ne_zero _)

lemma growth : Tendsto scale atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold scale
  simpa [powers,Real.log_pow] using
    ht.atTop_mul_const (Real.log_pos (by norm_num : (1:ℝ) < 2))

lemma height_powers : Tendsto (fun n => height (powers n : ℚ) / scale n) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun n => ?_
  rw [height_nat _ (positive n).le]
  exact (div_self (Real.log_pos (by exact_mod_cast positive n : (1:ℝ) < powers n)).ne').symm

theorem primes : ∃ p : ℕ → ℕ, (∀ n, Nat.Prime (p n) ∧ powers n < p n ∧ p n ≤ 2 * powers n) ∧
    Tendsto (fun n => height (powers n : ℚ) / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n => height (p n : ℚ) / scale n) atTop (𝓝 1) ∧
    Tendsto (fun n => count (powers n) / scale n) atTop (𝓝 0) ∧
    Tendsto (fun n => count (p n) / scale n) atTop (𝓝 1) := by
  choose p hp hnp hpn using fun n =>
    Nat.exists_prime_lt_and_le_two_mul (powers n) (Nat.ne_of_gt (lt_trans Nat.one_pos (positive n)))
  have hs (n) : 0 < scale n := Real.log_pos (by exact_mod_cast positive n)
  have ht : Tendsto (fun n => Real.log (p n) / scale n) atTop (𝓝 1) := by
    have hu := (growth.const_div_atTop (Real.log 2)).add_const 1
    rw [zero_add] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
    · intro n
      rw [le_div_iff₀ (hs n),one_mul]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.one_pos.trans (positive n)))
        (Nat.cast_le.mpr (hnp n).le)
    · intro n
      have hn : (0:ℝ) < powers n := Nat.cast_pos.mpr (Nat.one_pos.trans (positive n))
      have hh := Real.log_le_log (Nat.cast_pos.mpr (hp n).pos) (Nat.cast_le (α := ℝ) |>.mpr (hpn n))
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hn.ne'] at hh
      simpa only [show Real.log (powers n) = scale n from rfl, add_div,div_self (hs n).ne'] using
        div_le_div_of_nonneg_right hh (hs n).le
  refine ⟨p,fun n => ⟨hp n,hnp n,hpn n⟩,height_powers,
    ht.congr fun n => ?_,(growth.const_div_atTop (Real.log 2)).congr fun n => ?_,ht.congr fun n => ?_⟩
  · rw [height_nat _ (hp n).one_le]
  · rw [powers,count_power (⟨2,Nat.prime_two⟩ : Nat.Primes) _ (Nat.succ_ne_zero _)]
    simp
  · have h := count_power (⟨p n,hp n⟩ : Nat.Primes) 1 one_ne_zero
    simp at h
    rw [h]

end PrimeExample

/-! The height on the whole generated field cannot determine truncation. -/
section Profile
open Sequences

/-- All tuple heights, with the generator identified with T. -/
abbrev Profile := (I : Type) → [Fintype I] → (I → RatFunc ℚ) → WithBot ℝ

variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)

abbrev FieldAt (hu : (u : Filter ℕ) ≤ atTop) :=
  Global.L (fun _ : ℕ => ℚ) (growth.mono_left hu)

def profile (e : RatFunc ℚ →+* FieldAt hu) : Profile :=
  fun _ _ f => Global.h (growth.mono_left hu) (e ∘ f)

def Represents (e : RatFunc ℚ →+* FieldAt hu) (a : ℕ → ℕ) :=
  Ultrafield.mk (fun n => (a n : ℚ)) = (e RatFunc.X).val

lemma embed {a : ℕ → ℕ} (ha : Tendsto (fun n => height (a n : ℚ) / scale n) atTop (𝓝 1)) :
    ∃ e : RatFunc ℚ →+* FieldAt hu, Represents hu e a ∧
      Global.number (growth.mono_left hu) (e RatFunc.X) = 1 := by
  have hh := growth.mono_left hu
  have hb : Ultrafield.mk (fun n => (a n : ℚ)) ∈ Ultrafield.bddHeight hh := by
    refine Ultrafield.mk_mem_bddHeight.mpr ⟨2,?_⟩
    filter_upwards [hh.eventually (eventually_gt_atTop 0),
      (ha.mono_left hu).eventually (gt_mem_nhds one_lt_two)] with n hn h
    exact (div_le_iff₀ hn).mp h.le
  let x : FieldAt hu := ⟨_,hb⟩
  have hx : Global.number hh x = 1 := tendsto_nhds_unique
    (Global.number_limit hh (x := x) (X := fun n => (a n : ℚ)) rfl) (ha.mono_left hu)
  have ht : Transcendental ℚ x := by
    intro he
    have hm : IsAlgebraic ℚ (x.val : Q u) :=
      he.ringHom_of_comp_eq (RingHom.id ℚ) (Ultrafield.bddHeight hh).subtype
        (RingHom.id ℚ).injective (Subsingleton.elim _ _)
    obtain ⟨q,hq⟩ := rat_relativelyClosed hm
    refine zero_ne_one (((Global.small_iff hh x).mp ?_).symm.trans hx)
    rw [← hq, show algebraMap ℚ (Q u) q = (q : Q u) from
      DFunLike.congr_fun (Subsingleton.elim _ (Rat.castHom _)) q]
    exact SubfieldClass.ratCast_mem _ _
  let : Algebra ℚ (RatFunc ℚ) := RatFunc.instAlgebraOfPolynomial ℚ ℚ
  let e := (IntermediateField.adjoin ℚ {x}).val.toRingHom.comp
    (RatFunc.algEquivOfTranscendental x ht).toAlgHom.toRingHom
  have he : e RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x ht
  exact ⟨e,by rw [Represents,he], by rw [he]; exact hx⟩

/-- The same marked GVF, two ambient realizations, two different counts. -/
theorem same_heights :
    ∃ (p : ℕ → ℕ) (e f : RatFunc ℚ →+* FieldAt hu),
      (∀ n, Nat.Prime (p n) ∧ powers n < p n ∧ p n ≤ 2 * powers n) ∧
      Represents hu e powers ∧ Represents hu f p ∧ profile hu e = profile hu f ∧
      Tendsto (fun n => count (powers n) / scale n) atTop (𝓝 0) ∧
      Tendsto (fun n => count (p n) / scale n) atTop (𝓝 1) := by
  obtain ⟨p,hp,ha,hb,hc,hd⟩ := primes
  obtain ⟨e,he,he'⟩ := embed hu ha
  obtain ⟨f,hf,hf'⟩ := embed hu hb
  refine ⟨p,e,f,hp,he,hf,?_,hc,hd⟩
  funext I inst g
  change Global.h _ (e ∘ g) = Global.h _ (f ∘ g)
  by_cases hg : g = 0
  · simp [hg,Function.comp_def]
  obtain ⟨d,h⟩ := LineDegree.degree_formula (F := fun _ : ℕ => ℚ) (hh := growth.mono_left hu) hg
  rw [h e,h f,he',hf']

/-- Even allowing arbitrary functions of all tuple heights on ℚ(T),
the normalized truncated count for {0,∞} cannot be recovered. -/
theorem no_recovery :
    ¬ ∃ C : Profile → ℝ, ∀ (e : RatFunc ℚ →+* FieldAt hu) (a : ℕ → ℕ),
      Represents hu e a → Tendsto (fun n => count (a n) / scale n) u (𝓝 (C (profile hu e))) := by
  rintro ⟨C,h⟩
  obtain ⟨p,e,f,_,he,hf,hp,ha,hb⟩ := same_heights hu
  have h₀ := tendsto_nhds_unique (ha.mono_left hu) (h e _ he)
  rw [hp] at h₀
  exact zero_ne_one (h₀.trans (tendsto_nhds_unique (h f _ hf) (hb.mono_left hu)))

end Profile

section PrimeAtom
open scoped ENNReal
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Distribution Adelic Marked

def place (q : Nat.Primes) : Place ℚ := .fin (primeEquiv.symm q)

variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
  {e : RatFunc ℚ →+* FieldAt hu}

abbrev Space (hu : (u : Filter ℕ) ≤ atTop) (e : RatFunc ℚ →+* FieldAt hu) :=
  System u scale ((Ultrafield.bddHeight (growth.mono_left hu)).subtype.comp e)

lemma place_step (q : Nat.Primes) : step (place q) = Real.log q.val := by
  let v := primeEquiv.symm q
  have he : v.resPrime = q := primeEquiv.apply_symm_apply _
  have hw : v.e = 1 := (mul_eq_one.mp (show v.deg = 1 from v.place.rat_deg)).1
  change Real.log v.resPrime.val / (v.e:ℝ) = _
  rw [he,hw,Nat.cast_one,div_one]

lemma place_log (q : Nat.Primes) (m : ℕ) :
    Real.log ((place q).abv ((q.val ^ m : ℕ) : ℚ)) = -Real.log ((q.val ^ m : ℕ):ℝ) := by
  let v := primeEquiv.symm q
  have he : v.resPrime = q := primeEquiv.apply_symm_apply _
  have hv : (place q).abv (q.val : ℚ) = (q.val:ℝ)⁻¹ := by
    have h := v.abv_resPrime
    rw [he] at h
    exact h
  rw [Nat.cast_pow,map_pow,hv,inv_pow,Real.log_inv,Nat.cast_pow]

abbrev loc (u : Ultrafilter ℕ) (q : ℕ → Nat.Primes) :=
  graphPoint u (fun n => place (q n))

/-- Here d is the positive value of T. The residue field can have a
different step, even when the value group of ℚ(T) is always dℤ. -/
structure OnGraph (A : Space hu e) (q : ℕ → Nat.Primes) (r d : ℝ) : Prop where
  pos : 0 < d
  log : -Real.log (A.abs (loc u q) RatFunc.X) = d
  mass : A.D.μ.real {loc u q} * d = 1
  cyclic : {t : ℝ | ∃ z : RatFunc ℚ, z ≠ 0 ∧ Real.log (A.abs (loc u q) z) = t} =
    Set.range (fun k : ℤ => (k:ℝ)*d)
  gap : A.spacing (loc u q) = ENNReal.ofReal (r*d)

theorem atom (A : Space hu e) (q : ℕ → Nat.Primes) (m : ℕ → ℕ)
    {a : ℕ → ℕ} (ha : ∀ n, a n = (q n).val ^ m n) (hX : Represents hu e a)
    (h₁ : Tendsto (fun n => height (a n : ℚ) / scale n) atTop (𝓝 1))
    {r : ℝ} (hr : Tendsto (fun n => Real.log (q n).val / scale n) atTop (𝓝 r)) :
    ∃ d, OnGraph hu A q r d := by
  let v := loc u q
  let w := fun n => place (q n)
  let d := -Real.log (A.abs v RatFunc.X)
  have hlog := A.graph_log w (x := RatFunc.X) (X := fun n => (a n : ℚ)) hX
  have hm : A.D.μ.real {v} * d = 1 := by
    unfold d
    rw [mul_neg]
    refine tendsto_nhds_unique hlog.neg ((h₁.mono_left hu).congr ?_)
    intro n
    have hn : 1 ≤ a n := by rw [ha n]; exact Nat.one_le_pow _ _ (q n).property.pos
    rw [height_nat _ hn,Place.rat_weight,one_mul,ha n]
    simp only [w,place_log,neg_div,neg_neg]
  have hp : 0 < A.D.μ.real {v} := lt_of_le_of_ne MeasureTheory.measureReal_nonneg
    (fun h => zero_ne_one (by rw [← hm, ← h,zero_mul]))
  have hd : 0 < d := pos_of_mul_pos_right (one_pos.trans_eq hm.symm) hp.le
  have hc : LinearSystem.BoundedScalars ℚ (A.abs v) := by
    intro c
    change A.abs v (c : RatFunc ℚ) ≤ 1
    rw [Rat.cast_def,map_div₀,A.trivial _ _ c.den_ne_zero,div_one]
    exact (A.nonarch v).apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _)
  refine ⟨d,hd,rfl,hm,LineDegree.cyclic (A.nonarch v) hc ?_,?_⟩
  · apply (Real.log_lt_log_iff ((A.abs v).pos RatFunc.X_ne_zero) one_pos).mp
    rw [Real.log_one]
    exact neg_pos.mp hd
  · have hg := A.graph_gap w (c := r) hp ((hr.mono_left hu).congr fun n => by
      simp only [Place.rat_weight,one_mul,w,place_step])
    have he : r / A.D.μ.real {v} = r * d := div_eq_of_eq_mul hp.ne' (by
      rw [mul_assoc,mul_comm d,hm,mul_one])
    exact hg.trans (congrArg ENNReal.ofReal he)

end PrimeAtom

section GapExample
open scoped ENNReal
open Distribution Adelic

def twos : ℕ → Nat.Primes := fun _ => ⟨2,Nat.prime_two⟩

variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)

lemma realize (e : RatFunc ℚ →+* FieldAt hu) : Nonempty (Space hu e) := by
  have := LineDegree.countable
  obtain ⟨A,_⟩ := jointSpace (growth.mono_left hu) e (fun _ : Empty => 0) (fun i => i.elim)
  exact ⟨A⟩

/-- The two rows of the §2 table, including the groups of the completed
residue fields, with the same tuple heights on the generated field. -/
theorem different_groups :
    ∃ (q : ℕ → Nat.Primes) (e f : RatFunc ℚ →+* FieldAt hu)
        (A : Space hu e) (B : Space hu f) (d t : ℝ),
      Represents hu e powers ∧ Represents hu f (fun n => (q n).val) ∧
      profile hu e = profile hu f ∧
      OnGraph hu A twos 0 d ∧ OnGraph hu B q 1 t ∧
      A.values (loc u twos) = Set.univ ∧
      B.values (loc u q) = Set.range (fun j : ℤ => (j:ℝ)*t) := by
  obtain ⟨p,e,f,hp,he,hf,heq,_,hc⟩ := same_heights hu
  let q := fun n => (⟨p n,(hp n).1⟩ : Nat.Primes)
  obtain ⟨A⟩ := realize hu e
  obtain ⟨B⟩ := realize hu f
  obtain ⟨_,_,h₂,_⟩ := primes
  obtain ⟨d,hA⟩ := atom hu A twos (fun n => n+1) (fun _ => rfl) he h₂
    (r := 0) (by simpa [twos] using growth.const_div_atTop (Real.log 2))
  have hl : Tendsto (fun n => Real.log (q n).val / scale n) atTop (𝓝 1) := by
    refine hc.congr fun n => ?_
    have h := count_power (q n) 1 one_ne_zero
    rw [pow_one] at h
    exact congrArg (· / scale n) h
  have hh : Tendsto (fun n => height (p n : ℚ) / scale n) atTop (𝓝 1) :=
    hl.congr fun n => by rw [height_nat _ (hp n).1.one_le]
  obtain ⟨t,hB⟩ := atom hu B q (fun _ => 1) (fun n => (pow_one _).symm) hf hh hl
  refine ⟨q,e,f,A,B,d,t,he,hf,heq,hA,hB,A.graph_dense _ ?_,B.graph_discrete _ ?_ hB.pos⟩
  · have h := hA.gap
    rw [zero_mul,ENNReal.ofReal_zero] at h
    exact h
  · rw [hB.gap,one_mul]

end GapExample

section ArchComparison
open Sequences Global
variable {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)

/-- The local norm-one subgroup is strictly larger than the image of
the small multiplicative group. Here Hₙ = (n+1) log 2. -/
theorem norm_one_large :
    ∃ (e : FieldAt hu →+* Bounded.H (Arch.scaled scale) u) (x : FieldAt hu),
      (∀ y : FieldAt hu, y ≠ 0 → y.val ∈ small (growth.mono_left hu) → ‖e y‖ = 1) ∧
      Ultrafield.mk (fun n => 1 + (powers n : ℚ)⁻¹) = x.val ∧ ‖e x‖ = 1 ∧
      number (growth.mono_left hu) x = 1 ∧ x.val ∉ small (growth.mono_left hu) := by
  let hh := growth.mono_left hu
  obtain ⟨e,h⟩ := Arch.comparison hh (F := fun _ => ℚ) (fun _ => Rat.castHom _)
    (r := 1) (by simp)
  have h₂ := height_powers
  obtain ⟨f,hf,_⟩ := embed hu h₂
  let x := 1 + (f RatFunc.X)⁻¹
  let X (n : ℕ) := 1 + (powers n : ℚ)⁻¹
  have hX : Ultrafield.mk X = x.val := by
    change Ultrafield.mk (1 + (fun n => (powers n : ℚ))⁻¹) = _
    rw [map_add, map_one, Ultrafield.mk_inv, hf]
    rfl
  have hn : number hh x = 1 := by
    have ht := number_limit hh hX
    have h₁ := hh.const_div_atTop (Real.log 2)
    have hb := (h₂.mono_left hu).sub h₁
    have hd := h₁.add (h₂.mono_left hu)
    rw [sub_zero] at hb
    rw [zero_add] at hd
    apply le_antisymm
    · apply le_of_tendsto_of_tendsto ht hd
      filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by
        simpa only [height_one,zero_add,height_inv] using height_add_le (1:ℚ) (powers n : ℚ)⁻¹) hn
    · apply le_of_tendsto_of_tendsto hb ht
      filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ hn
      have hc := height_sub_le (X n) 1
      rw [show X n - 1 = (powers n : ℚ)⁻¹ from add_sub_cancel_left _ _,
        height_inv, height_one, add_zero, add_comm] at hc
      exact sub_le_iff_le_add.mpr hc
  refine ⟨e,x,fun y => (h y).2.2,hX,?_,hn,fun hm =>
    one_ne_zero (hn.symm.trans ((small_iff hh x).mp hm))⟩
  have hl := (h x).1 X hX
  have he : Tendsto (fun n => (max 1 (scale n))⁻¹) u (𝓝 0) :=
    (tendsto_atTop_mono (fun n => le_max_right 1 (scale n)) hh).inv_tendsto_atTop
  have hupp := (Real.continuousAt_const_rpow (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp he
  rw [Real.rpow_zero] at hupp
  have hnorm (n : ℕ) : ‖(Rat.castHom ℂ) (X n)‖ = 1 + (powers n : ℝ)⁻¹ := by
    rw [Rat.coe_castHom,Complex.norm_ratCast]
    simp only [X,Rat.cast_add,Rat.cast_one,Rat.cast_inv,Rat.cast_natCast]
    exact abs_of_nonneg (by positivity)
  apply tendsto_nhds_unique hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupp
  · intro n
    simp only [hnorm]
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro n
    simp only [hnorm,Function.comp_apply]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    have hP : (1:ℝ) ≤ powers n := by exact_mod_cast (positive n).le
    simpa only [one_add_one_eq_two] using add_le_add_right (inv_le_one_of_one_le₀ hP) 1

end ArchComparison

end VojtaGVF.PrimeExample
