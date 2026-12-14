module

public import VojtaGVF.CRT
import all OAI.NumberTheory.Transcendence.Deep.RZ.Basic
import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalSteps
import OAI.NumberTheory.Transcendence.Arith.Place.Product

@[expose] public section
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Unbounded.Switch

namespace VojtaGVF.Bonus
open Marked Sequences
open scoped Classical
variable {ι M K I : Type} [Field M] [Field K] [Algebra M K]
  {u : Ultrafilter ι} {H : ι → ℝ}

/-- The strict valuative test for a fixed set of possible auxiliary
Jacobians over the coefficient field M. -/
def Pays (M : Type) [Field M] [Algebra M K] (x y : I → K) (d : K) (T : Set K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c, algebraMap M K c ∈ O) → (∀ i, x i ∈ O) →
    (O.valuation d ≠ 1 ∨ ∃ i, y i ∉ O) → ∃ j ∈ T, 1 < O.valuation (d * j)

theorem step_le {p : Nat.Primes} {q : ℚ} (h : 1 < vp p q) : (p.val : ℝ) ≤ vp p q := by
  let w := primeEquiv.symm p
  have hw : w.e = 1 := (mul_eq_one.mp (show w.deg = 1 from w.place.rat_deg)).1
  have hs : step w.place = Real.log p.val := by
    have hwp : w.resPrime = p := primeEquiv.apply_symm_apply _
    simp [step, hw, hwp]
  have ht := log_add_step_le (v := w.place) (y := q) one_ne_zero ((map_one _).trans_lt h)
  rw [map_one,Real.log_one,zero_add,hs] at ht
  exact (Real.log_le_log_iff (Nat.cast_pos.mpr p.property.pos) (one_pos.trans h)).mp ht

omit [Field M] in
/-- Cost of discarding the denominator primes of finitely many
moving coefficients. The same finite list works throughout the sequence. -/
theorem exceptions (hh : Tendsto H u atTop) (c : M → Q u)
    (hm : ∀ a, c a ∈ k hh) (S : Finset M) :
    ∃ B : ι → Finset Nat.Primes,
      Tendsto (fun i => CRT.width (B i) / H i) u (𝓝 0) ∧
      ∀ i p, p ∉ B i ↔ ∀ a ∈ S, vp p ((c a).rep i) ≤ 1 := by
  let bad (i : ι) := {p : Nat.Primes | ∃ a ∈ S, 1 < vp p ((c a).rep i)}
  have hb (i) : (bad i).Finite := by
    let w (p : Nat.Primes) := Place.fin (primeEquiv.symm p)
    have hi : Function.Injective w := Place.fin_injective.comp primeEquiv.symm.injective
    have h (a : M) : {p | 1 < vp p ((c a).rep i)}.Finite := by
      exact ((eventually_cofinite.mp (Place.eventually_le_one ((c a).rep i))).preimage
        hi.injOn).subset fun p hp => not_le.mpr hp
    exact (S.finite_toSet.biUnion (fun a _ => h a)).subset fun p hp => by simpa [bad] using hp
  refine ⟨fun i => (hb i).toFinset,?_,fun i p => by simp [bad]⟩
  have hu : Tendsto (fun i => ∑ a ∈ S, height ((c a).rep i) / H i) u (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun a _ =>
      (show Tendsto (fun i => height ((c a).rep i) / H i) u (𝓝 0) from hm a))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hh.eventually (eventually_ge_atTop 0)] with i hi
    exact div_nonneg (Finset.sum_nonneg fun p _ =>
      Real.log_nonneg (Nat.one_le_cast.mpr p.property.one_le)) hi
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with i hi
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hi
  refine le_trans ?_ (Finset.sum_le_sum fun a _ =>
    CRT.finite_cost (hb i).toFinset ((c a).rep i))
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨a,ha,h⟩ := (hb i).mem_toFinset.mp hp
  refine le_trans ?_ (Finset.single_le_sum (fun b (_ : b ∈ S) =>
    Real.log_nonneg (le_max_left _ (vp p ((c b).rep i)))) ha)
  exact Real.log_le_log (Nat.cast_pos.mpr p.property.pos) ((step_le h).trans (le_max_right ..))

local notation "Z" => ι × Nat.Primes

variable (v : Ultrafilter (ι × Nat.Primes)) (φ : K →+* Q u)

/-- A moving prime tests integrality without a rescaling or an error.
This ring need not contain all small elements. -/
private def strictRing : ValuationSubring K where
  carrier := {x | ∃ a : ι → ℚ, Ultrafield.mk a = φ x ∧ ∀ᶠ z : (ι × Nat.Primes) in v.toFilter, vp z.2 (a z.1) ≤ 1}
  zero_mem' := ⟨0,by simp,Eventually.of_forall fun _ => by simp⟩
  one_mem' := ⟨1,by simp,Eventually.of_forall fun _ => by simp⟩
  neg_mem' := by
    rintro _ ⟨a,e,h⟩
    exact ⟨-a,by rw [map_neg,e,map_neg],by simpa using h⟩
  add_mem' := by
    rintro _ _ ⟨a,e,h⟩ ⟨b,d,g⟩
    refine ⟨a+b,by rw [map_add,e,d,map_add],?_⟩
    filter_upwards [h,g] with z hz gz
    exact ((primeEquiv.symm z.2).isNonarchimedean _ _).trans (max_le hz gz)
  mul_mem' := by
    rintro _ _ ⟨a,e,h⟩ ⟨b,d,g⟩
    refine ⟨a*b,by rw [map_mul,e,d,map_mul],?_⟩
    filter_upwards [h,g] with z hz gz
    rw [Pi.mul_apply,map_mul]
    exact (mul_le_of_le_one_left ((vp z.2).nonneg _) hz).trans gz
  mem_or_inv_mem' x := by
    obtain ⟨a,e⟩ := Ultrafield.mk_surjective (φ x)
    rcases Ultrafilter.eventually_or.mp
        (show ∀ᶠ z : (ι × Nat.Primes) in v.toFilter, vp z.2 (a z.1) ≤ 1 ∨ 1 ≤ vp z.2 (a z.1) from
          Eventually.of_forall fun _ => le_total ..) with h | h
    · exact Or.inl ⟨a,e,h⟩
    refine Or.inr ⟨a⁻¹, by rw [Ultrafield.mk_inv,e,map_inv₀],?_⟩
    filter_upwards [h] with z hz
    simpa using inv_le_one_of_one_le₀ hz

private lemma strict_iff (h : Tendsto Prod.fst v.toFilter u.toFilter)
    {a : ι → ℚ} {x : K} (ha : Ultrafield.mk a = φ x) :
    x ∈ strictRing v φ ↔ ∀ᶠ z : (ι × Nat.Primes) in v.toFilter, vp z.2 (a z.1) ≤ 1 := by
  refine ⟨?_,fun e => ⟨a,ha,e⟩⟩
  rintro ⟨b,hb,he⟩
  filter_upwards [h.eventually (Ultrafield.mk_eq_mk.mp (ha.trans hb.symm)),he] with z hz he
  rwa [hz]

private lemma strict_one (h : Tendsto Prod.fst v.toFilter u.toFilter)
    {a : ι → ℚ} {x : K} (ha : Ultrafield.mk a = φ x)
    (hx : (strictRing v φ).valuation x = 1) :
    ∀ᶠ z : Z in v.toFilter, vp z.2 (a z.1) = 1 := by
  have ht : x ≠ 0 := ((strictRing v φ).valuation.ne_zero_iff).mp (hx.trans_ne one_ne_zero)
  have hn : Ultrafield.mk (u := u) a ≠ 0 := by rwa [ha,map_ne_zero]
  have h₁ := (strict_iff v φ h ha).mp
    (((strictRing v φ).valuation_le_one_iff x).mp hx.le)
  have h₂ := (strict_iff v φ h (x := x⁻¹) (a := a⁻¹)
    (by rw [Ultrafield.mk_inv,ha,map_inv₀])).mp
    (((strictRing v φ).valuation_le_one_iff _).mp (by simp [hx]))
  filter_upwards [h₁,h₂,h.eventually (Ultrafilter.eventually_not.mpr
    (mt Ultrafield.mk_eq_zero.mpr hn))] with z h₁ h₂ hn
  rw [Pi.inv_apply,map_inv₀] at h₂
  exact h₁.antisymm ((inv_le_one₀ ((vp z.2).pos hn)).mp h₂)

variable [Finite I] {x y : I → K} {d : K} {T : Set K}
    {X Y : I → ι → ℚ} {D : ι → ℚ}
    (hX : ∀ i, Ultrafield.mk (X i) = φ (x i))
    (hY : ∀ i, Ultrafield.mk (Y i) = φ (y i))
    (hD : Ultrafield.mk D = φ d)

def New (w : AbsoluteValue ℚ ℝ) (X Y : I → ℚ) (D : ℚ) : Prop :=
  (∀ j, w (X j) ≤ 1) ∧ (w D ≠ 1 ∨ ∃ j, 1 < w (Y j))

/-- Finitely many integrality tests. If there is no strict gain,
nothing new can happen at the place. -/
def Covers (x y : I → K) (d : K) (S : Finset M) {T : Set K} (R : Finset T) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ S, algebraMap M K c ∈ O) →
    (∀ i, x i ∈ O) → (∀ b ∈ R, d * b.val ∈ O) →
    O.valuation d = 1 ∧ ∀ i, y i ∈ O

/-- Choose both lists on the Riemann–Zariski space, before taking
any specialization in rational numbers. -/
theorem Pays.cover (h : Pays M x y d T) :
    ∃ (S : Finset M) (R : Finset T), Covers x y d S R := by
  by_contra! bad
  have fail (p : Finset M × Finset T) :
      ∃ O : ValuationSubring K, (∀ c ∈ p.1, algebraMap M K c ∈ O) ∧
        (∀ i, x i ∈ O) ∧ (∀ b ∈ p.2, d * b.val ∈ O) ∧
        ¬(O.valuation d = 1 ∧ ∀ i, y i ∈ O) := by
    simpa only [Covers,not_forall,exists_prop] using (bad p.1 p.2)
  choose V hc hx hd hf using fail
  let l := Ultrafilter.of (atTop : Filter (Finset M × Finset T))
  obtain ⟨v,hv⟩ := RZ.ufp (l.map fun p => (⟨V p⟩ : RZ K))
  have e (z : K) : z ∈ v.ring ↔ ∀ᶠ p in l, z ∈ V p :=
    hv (RZ.basic z) (Set.mem_range_self z)
  have H (c : M) : algebraMap M K c ∈ v.ring := by
    apply (e _).mpr
    filter_upwards [(eventually_ge_atTop (({c},∅) : Finset M × Finset T)).filter_mono
      (Ultrafilter.of_le _)] with p hp
    exact hc p c (hp.1 (Finset.mem_singleton_self _))
  have hs : v.ring.valuation d = 1 ∧ ∀ i, y i ∈ v.ring := by
    by_contra hn
    obtain ⟨b,hb,hg⟩ := h v.ring H (fun i => (e _).mpr (.of_forall fun p => hx p i))
      (by simpa only [not_and_or,not_forall] using hn)
    apply hg.not_ge
    rw [v.ring.valuation_le_one_iff,e]
    let b' : T := ⟨b,hb⟩
    filter_upwards [(eventually_ge_atTop ((∅,{b'}) : Finset M × Finset T)).filter_mono
      (Ultrafilter.of_le _)] with p hp
    exact hd p b' (hp.2 (Finset.mem_singleton_self _))
  have hn : d ≠ 0 := v.ring.valuation.ne_zero_iff.mp (hs.1.trans_ne one_ne_zero)
  have hu : d⁻¹ ∈ v.ring := (v.ring.valuation_le_one_iff _).mp (by simp [hs.1])
  obtain ⟨p,ha,hb,hy⟩ := ((e d).mp ((v.ring.valuation_le_one_iff _).mp hs.1.le) |>.and
    (((e _).mp hu).and (eventually_all.mpr fun i => (e _).mp (hs.2 i)))).exists
  exact hf p ⟨((V p).valuation_le_one_iff _).mpr ha |>.antisymm (by
    have hh := ((V p).valuation_le_one_iff _).mpr hb
    rwa [map_inv₀,inv_le_one₀ ((V p).valuation.pos_iff.mpr hn)] at hh),hy⟩

include hX hY hD in
private lemma uniform {S : Finset M} {R : Finset T} (h : Covers x y d S R) :
    ∀ᶠ n in u, ∀ p, (∀ c ∈ S, vp p ((φ (algebraMap M K c)).rep n) ≤ 1) →
      New (vp p) (fun j => X j n) (fun j => Y j n) (D n) →
        ∃ j ∈ R, (p.val : ℝ) ≤ vp p (D n * (φ j.val).rep n) := by
  by_contra! bad
  let fail (z : Z) : Prop :=
    (∀ c ∈ S, vp z.2 ((φ (algebraMap M K c)).rep z.1) ≤ 1) ∧
    New (vp z.2) (fun j => X j z.1) (fun j => Y j z.1) (D z.1) ∧
    ∀ b ∈ R, vp z.2 (D z.1 * (φ b.val).rep z.1) < z.2.val
  have hn : ∃ᶠ z in comap Prod.fst u.toFilter, fail z := by
    intro he
    obtain ⟨n,⟨p,hc,hp,hr⟩,hg⟩ := (Filter.Eventually.and bad (eventually_comap.mp he)).exists
    exact hg (n,p) rfl ⟨hc,hp,hr⟩
  obtain ⟨l,hl⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hn)
  have hp : Tendsto Prod.fst l.toFilter u.toFilter :=
    map_le_iff_le_comap.mpr (hl.trans inf_le_left)
  have he : ∀ᶠ z in l, fail z := le_principal_iff.mp (hl.trans inf_le_right)
  have hc (c) (h : c ∈ S) : algebraMap M K c ∈ strictRing l φ :=
    (strict_iff l φ hp (Ultrafield.mk_rep _)).mpr (he.mono fun _ hz => hz.1 c h)
  have hx (i) : x i ∈ strictRing l φ :=
    (strict_iff l φ hp (hX i)).mpr (he.mono fun _ hz => hz.2.1.1 i)
  have hr (b : T) (hb : b ∈ R) : d * b.val ∈ strictRing l φ := by
    apply (strict_iff l φ hp (a := D * (φ b.val).rep) (x := d * b.val)
      (by rw [map_mul,hD,Ultrafield.mk_rep,map_mul])).mpr
    exact he.mono fun z hz => le_of_not_gt fun h => (hz.2.2 b hb).not_ge (step_le h)
  obtain ⟨hd,hy⟩ := h _ hc hx hr
  obtain ⟨z,hz,hd',hy'⟩ := (he.and ((strict_one l φ hp hD hd).and
    (eventually_all.mpr fun i => (strict_iff l φ hp (hY i)).mp (hy i)))).exists
  rcases hz.2.1.2 with h|⟨i,h⟩
  · exact h hd'
  · exact h.not_ge (hy' i)

include hX hY hD in
/-- The very same lists apply for every realization in the arithmetic
ultrafield, even when the representatives are chosen independently. -/
theorem finite_bonus (hh : Tendsto H u atTop)
    (hm : ∀ c, φ (algebraMap M K c) ∈ k hh)
    {S : Finset M} {R : Finset T} (h : Covers x y d S R) :
    ∃ B : ι → Finset Nat.Primes,
      Tendsto (fun n => CRT.width (B n) / H n) u (𝓝 0) ∧
      (∀ n p, p ∉ B n ↔ ∀ c ∈ S, vp p ((φ (algebraMap M K c)).rep n) ≤ 1) ∧
      ∀ᶠ n in u, ∀ p, p ∉ B n →
        New (vp p) (fun j => X j n) (fun j => Y j n) (D n) →
        ∃ j ∈ R, (p.val : ℝ) ≤ vp p (D n * (φ j.val).rep n) := by
  obtain ⟨B,hB,hb⟩ := exceptions hh _ hm S
  exact ⟨B,hB,hb,(uniform φ hX hY hD h).mono fun n hn p hp => hn p ((hb n p).mp hp)⟩

end VojtaGVF.Bonus
