module

public import VojtaGVF.CRT
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalInterpolation
public import OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation
import OAI.NumberTheory.Vojta.Unbounded.Switch.PlaceSums
import OAI.NumberTheory.Vojta.Unbounded.Switch.NewPlaceBound
import all OAI.NumberTheory.Vojta.Unbounded.Switch.SwitchPrinciple
import all OAI.NumberTheory.Vojta.Unbounded.Switch.StateInterpolation
import Mathlib.Tactic.Ring
import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedJacobianBound
import OAI.NumberTheory.Vojta.Unbounded.Switch.SeparatedJacobianBound
import OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import all OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
import OAI.NumberTheory.Vojta.Unbounded.Switch.ElementaryInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.MonicInterpolation

@[expose] public section
noncomputable section

section RootEstimate
open Polynomial
open scoped Nat
namespace VojtaGVF.RootEstimate

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {P : K[X]} {u β : K} {c : ℝ}

def jet (P : K[X]) (u : K) (j : ℕ) := (derivative^[j] P).eval u

/-- The form with the distance multiplied across the inequality also
works when the value group has not been normalized. -/
def Large (v : AbsoluteValue K ℝ) (P : K[X]) (u β : K) (c : ℝ) : Prop :=
  ∃ j < P.natDegree, c ≤ v (jet P u (j+1) / jet P u j) * v (u - β)

private def term (P : K[X]) (u β : K) (j : ℕ) :=
  (taylor u P).coeff j * (β-u)^j

private lemma expansion (hr : P.eval β = 0) :
    ∑ j ∈ Finset.range P.natDegree, term P u β (j+1) = - P.eval u := by
  rw [← taylor_eval_sub u,eval_eq_sum_range,natDegree_taylor,Finset.sum_range_succ',
    pow_zero,mul_one,taylor_coeff_zero] at hr
  exact eq_neg_of_add_eq_zero_left hr

private lemma term_value (v : AbsoluteValue K ℝ) (P : K[X]) (u β : K) (j : ℕ) :
    v (j ! : K) * v (term P u β j) = v (jet P u j) * v (u-β)^j := by
  have h : jet P u j = (j ! : K) * (taylor u P).coeff j := by
    rw [jet, ← factorial_smul_hasseDeriv,taylor_coeff, LinearMap.smul_apply,
      eval_smul,nsmul_eq_mul]
  rw [h,term,map_mul,map_pow,map_mul,mul_assoc,v.map_sub β]

private lemma too_small (h : ¬ Large v P u β c)
    (hn : ∀ j < P.natDegree, jet P u j ≠ 0) (j : ℕ) (hj : j < P.natDegree) :
    v ((j+1)! : K) * v (term P u β (j+1)) < v (P.eval u) * c ^ (j+1) := by
  rw [term_value]
  induction j with
  | zero =>
    have h' := lt_of_not_ge (fun e => h ⟨0,hj,e⟩)
    rw [map_div₀,div_mul_eq_mul_div,div_lt_iff₀ (v.pos (hn _ hj)),mul_comm c] at h'
    rw [pow_one,pow_one]
    exact h'
  | succ j ih =>
    have h' := lt_of_not_ge (fun e => h ⟨j+1,hj,e⟩)
    rw [map_div₀,div_mul_eq_mul_div,div_lt_iff₀ (v.pos (hn _ hj)),mul_comm c] at h'
    rw [pow_succ _ (j+1),← mul_assoc, mul_right_comm, pow_succ c (j+1),← mul_assoc]
    have h'' := mul_le_mul_of_nonneg_right h'.le (pow_nonneg (v.nonneg (u-β)) (j+1))
    have hpos : 0 < c := lt_of_le_of_lt (mul_nonneg (v.nonneg (jet P u 1 / jet P u 0))
      (v.nonneg (u-β))) (lt_of_not_ge (fun e => h ⟨0,Nat.zero_lt_of_lt hj,e⟩))
    rw [mul_right_comm _ c] at h''
    exact h''.trans_lt (mul_lt_mul_of_pos_right (ih (Nat.lt_of_succ_lt hj)) hpos)

/-- The minimum is taken over the positive derivative orders. -/
def factor (v : AbsoluteValue K ℝ) {m : ℕ} (hm : 0 < m) : ℝ :=
  (Finset.range m).inf' ⟨0, Finset.mem_range.mpr hm⟩
    (fun j => v ((j+1)! : K) ^ (((j+1 : ℕ):ℝ)⁻¹))

/-- Lemma 4.1 at any nonarchimedean place of the splitting field. -/
theorem nonarchimedean [CharZero K] (hv : IsNonarchimedean v) (hm : 0 < P.natDegree)
    (hr : P.eval β = 0) (hn : ∀ j < P.natDegree, jet P u j ≠ 0) :
    Large v P u β (factor v hm) := by
  by_contra h
  let c := factor v hm
  have hc : 0 ≤ c := Finset.le_inf' _ _ (fun i _ => Real.rpow_nonneg (v.nonneg _) _)
  have hb (j) (hj : j ∈ Finset.range P.natDegree) :
      v (term P u β (j+1)) < v (P.eval u) := by
    have hf : 0 < v ((j+1)! : K) := v.pos (by exact_mod_cast (Nat.factorial_pos (j+1)).ne')
    have hpow : c ^ (j+1) ≤ v ((j+1)! : K) :=
      (pow_le_pow_left₀ hc (Finset.inf'_le _ hj) _).trans_eq
        (Real.rpow_inv_natCast_pow hf.le (Nat.succ_ne_zero j))
    apply lt_of_mul_lt_mul_left _ hf.le
    rw [mul_comm _ (v (P.eval u))]
    exact (too_small h hn j (Finset.mem_range.mp hj)).trans_le
      (mul_le_mul_of_nonneg_left hpow (v.nonneg _))
  have hne : (Finset.range P.natDegree).Nonempty := ⟨0,Finset.mem_range.mpr hm⟩
  have hi := (hv.apply_sum_le_sup (g := fun j => term P u β (j+1)) hne).trans_lt
    ((Finset.sup'_lt_iff hne).mpr hb)
  rw [expansion hr,v.map_neg] at hi
  exact (lt_irrefl _ hi)

lemma factor_pos [CharZero K] (v : AbsoluteValue K ℝ) {m : ℕ} (hm : 0 < m) :
    0 < factor v hm := by
  refine (Finset.lt_inf'_iff _).mpr (fun j _ => Real.rpow_pos_of_pos (v.pos ?_) _)
  exact_mod_cast (Nat.factorial_pos _).ne'

/-- At the good primes there is no loss coming from factorials. -/
theorem factor_eq_one {m : ℕ} (hm : 0 < m) (hv : ∀ n < m, v (((n+1 : ℕ)) : K) = 1) :
    factor v hm = 1 := by
  have hi (n : ℕ) (hn : n ≤ m) : v (n ! : K) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,map_mul,ih (Nat.le_of_succ_le hn),
        hv _ (Nat.succ_le_iff.mp hn), one_mul]
  have he (j : ℕ) (hj : j ∈ Finset.range m) :
      v ((j+1)! : K) ^ (((j+1 : ℕ):ℝ)⁻¹) = 1 := by
    rw [hi _ (Finset.mem_range.mp hj),Real.one_rpow]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_range.mpr hm)).trans_eq
    (he _ (Finset.mem_range.mpr hm))) (Finset.le_inf' _ _ (fun j hj => (he j hj).ge))

/-- Lemma 4.1 at infinity. A finite geometric sum suffices here. -/
theorem archimedean (hv : ∀ n : ℕ, 1 ≤ v (n ! : K)) (hm : 0 < P.natDegree)
    (hr : P.eval β = 0) (hn : ∀ j < P.natDegree, jet P u j ≠ 0) :
    Large v P u β (1/2) := by
  by_contra h
  have hp : 0 < v (P.eval u) := v.pos (hn 0 hm)
  have hi (j) (hj : j ∈ Finset.range P.natDegree) :
      v (term P u β (j+1)) ≤ v (P.eval u) * (1/2)^(j+1) :=
    (le_mul_of_one_le_left (v.nonneg _) (hv _)).trans
      (too_small h hn j (Finset.mem_range.mp hj)).le
  have hsum : (∑ j ∈ Finset.range P.natDegree, (1/2:ℝ)^(j+1)) < 1 := by
    simp only [pow_succ,← Finset.sum_mul]
    linarith only [geom_sum_mul (1/2 : ℝ) P.natDegree,
      pow_pos (by norm_num : (0:ℝ) < 1/2) P.natDegree]
  have h' := (v.sum_le _ _).trans (Finset.sum_le_sum hi)
  rw [expansion hr, v.map_neg, ← Finset.mul_sum] at h'
  exact (mul_lt_of_lt_one_right hp hsum).not_ge h'

/-- The strict gain used at a new prime. Substitute β = G(α),
u = G(U) and d = G'(U), with α the nearest critical point. -/
theorem gain [CharZero K] (hv : IsNonarchimedean v) (hm : 0 < P.natDegree)
    (hu : ∀ n < P.natDegree, v (((n+1 : ℕ)) : K) = 1)
    (hr : P.eval β = 0) (hn : ∀ j < P.natDegree, jet P u j ≠ 0)
    {d : K} (hd : v (u-β) < v d) :
    ∃ j < P.natDegree, 1 < v (d * (jet P u (j+1) / jet P u j)) := by
  obtain ⟨j,hj,hc⟩ := nonarchimedean hv hm hr hn
  rw [factor_eq_one hm hu] at hc
  refine ⟨j,hj,?_⟩
  rw [map_mul,mul_comm]
  exact hc.trans_lt (mul_lt_mul_of_pos_left hd
    (pos_of_mul_pos_left (zero_lt_one.trans_le hc) (v.nonneg _)))

end VojtaGVF.RootEstimate

end RootEstimate

/-!
An implementation of §4 using the CRT parameter over ℚ. We use the
specialization estimates, extension of the place sets and accounting
lemma from OAI's StateInterpolation and SwitchPrinciple. The choice of t
and the proof of the signed loss estimate are in PrecisionChoice.
-/
section Switch
open Filter Real
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded.Switch
open OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
namespace VojtaGVF.Switching

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  {x : I → (stage hh).K} {J : Finset (stage hh).K} {σ : J → Bool}
  {S : ι → Finset (Place ℚ)} {η : ℝ}

/-- After choosing a chart at every place, obtain one admissible
parameter. The single signed error sum over S includes the logarithms
of the last coordinates t−σ and the archimedean approximation. -/
theorem interpolate [Finite I] (hS : Admissible x S) (hn : ∀ j ∈ J, j ≠ 0)
    (sel : ι → Place ℚ → J)
    (hs : ∀ a, ∃ g, AtStates σ a g ∧ ∀ᶠ t in cocountable, SwitchTo x σ g t) (he : 0 < η) :
    ∃ g t, SwitchTo x σ g t ∧ ∃ E : ι → Place ℚ → ℝ, ∀ᶠ i in u,
      (∀ v : Place ℚ, ¬v.IsInf → v.abv ((stage hh).ev t i) ≤ 1) ∧
      (∑ v ∈ S i, v.weight * E i v) ≤ η * H i ∧
      ∀ v ∈ S i, v.abv ((stage hh).ev (sel i v) i) ≤
        v.abv ((stage hh).ev (g (sel i v) t / (t - state (σ (sel i v)))) i) *
          exp (E i v) := by
  let s := stage hh
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff
    (P := fun a i => σ (sel i arch) = a) (f := u) |>.mp (.of_forall fun _ => ⟨_,rfl⟩)
  obtain ⟨g,hg,ht⟩ := hs a
  -- A second specialization at infinity is used for the repeated state.
  let B := J ⊕ {j : J // σ j = a}
  let j : B → J := Sum.elim id Subtype.val
  let z : B → Option s.K := Sum.elim (fun k => some (state (σ k))) (fun _ => none)
  have sp : ∀ b, Specializes (z b) (g (j b)) (j b) := by
    rintro (b|b)
    · exact hg.1 b
    · exact hg.2 _ b.2
  choose p hp hb using fun b => precision_specializes hS (sp b) (hn _ (j b).2)
  obtain ⟨q,hq,hle⟩ := precision_upper hp
  obtain ⟨t,⟨ht',hh'⟩,_,hc⟩ :=
    generic hh hS (fun i => σ ∘ sel i) hq (half_pos he) (ht.and (eventually_all.mpr hb))
  let E (i : ι) (v : Place ℚ) :=
    log (v.abv (s.ev t i - state (σ (sel i v)))) + Gauge.arch v (log 4)
  refine ⟨g,t,ht',E,?_⟩
  filter_upwards [ha,hc, (hh.const_mul_atTop (half_pos he)).eventually (eventually_ge_atTop (log 4)),
    s.ev_inv t,ev_coord_state t,eventually_all.mpr hh',
    eventually_all.mpr fun k => s.ev_div (g k t) (t - state (σ k))] with i ha hc hw hi h0 hlocal hd
  refine ⟨hc.integral,?_,fun v hv => ?_⟩
  · simp only [E,mul_add,Finset.sum_add_distrib]
    have h := sum_le_hasMean (Gauge.hasMean_arch (log 4))
      (fun v => Gauge.arch_nonneg v (log_nonneg (by norm_num))) (S i)
    exact (add_le_add hc.cost (h.trans hw)).trans_eq (by ring)
  · have hex : ∃ b, j b = sel i v ∧ v.abv (s.ev (coord (z b) t) i) ≤ exp (-q i v) := by
      rcases eq_or_ne v arch with rfl | h
      · refine ⟨Sum.inr ⟨_,ha⟩,rfl,?_⟩
        change arch.abv (s.ev t⁻¹ i) ≤ _
        rw [show s.ev t⁻¹ i = (s.ev t i)⁻¹ from hi]
        exact hc.closeInfinity
      · refine ⟨Sum.inl (sel i v),rfl,?_⟩
        simpa only [Function.comp_apply,← h0] using! hc.close v hv h
    obtain ⟨b,e,hm⟩ := hex
    have h := hlocal b v (hm.trans (exp_le_exp.mpr (neg_le_neg (hle b i v))))
    rw [e] at h
    have hp := v.abv.pos (hc.avoids (σ (sel i v)))
    change v.abv (s.ev (sel i v) i) ≤ v.abv
      (s.ev (g (sel i v) t / (t - state (σ (sel i v)))) i) * exp (_ + _)
    simp only [coord] at h0
    rw [hd,h0,map_div₀,exp_add,exp_log hp,← mul_assoc,div_mul_cancel₀ _ hp.ne']
    exact h

/-- Choose a maximizing chart separately at each place. On S' ∖ S
the auxiliary charts pay at least the local step. The product formula
then removes the common Jacobian factor. -/
theorem canSwitch (hh : Tendsto H u atTop) : (stage hh).CanSwitch := by
  intro I _ x J hn σ hs S hS ε hε
  let s := stage hh
  by_cases hJ : J.Nonempty
  case neg => exact .of_forall fun _ _ h => (hJ ⟨_,h arch⟩).elim
  choose a ha hmax using fun (i : ι) (v : Place ℚ) =>
    Finset.exists_max_image J (fun j => log (v.abv (s.ev j i))) hJ
  let sel i v : J := ⟨a i v,ha i v⟩
  obtain ⟨g,t,⟨y,d,Z,_,hp,hy⟩,E,he⟩ := interpolate hS hn sel hs (half_pos hε)
  obtain ⟨S',hS',L,hL,hex⟩ := exists_admissible_extension hS (he.mono fun _ h => h.1) hp
  obtain ⟨T,hT,hj,hg⟩ := hy L hL
  filter_upwards [he,hex,hg S' hS' _ (half_pos hε), T.eventually_all.mpr fun z _ => s.ev_mul d z,
    J.eventually_all.mpr fun j hj => s.ev_ne_zero (hn j hj)] with i he hex hi hm hn' j hj'
  obtain ⟨_,hE,hold⟩ := he
  obtain ⟨hsub,hd,hnew⟩ := hex
  have hz (v : Place ℚ) : ∃ z ∈ T,
      (v ∈ S i → v.abv (s.ev (sel i v) i) ≤ v.abv (s.ev d i * s.ev z i) * exp (E i v)) ∧
      (v ∈ S' i → v ∉ S i → 1 < v.abv (s.ev d i * s.ev z i)) := by
    by_cases hv : v ∈ S' i ∧ v ∉ S i
    · obtain ⟨z,hz,h⟩ := hnew v hv.1 hv.2
      rw [hm z (hT hz)] at h
      exact ⟨z,hT hz,fun h' => (hv.2 h').elim,fun _ _ => h⟩
    · obtain ⟨z,hz,h⟩ := hj (sel i v)
      refine ⟨z,hz,?_,fun h h' => (hv ⟨h,h'⟩).elim⟩
      rw [← hm z hz,h]
      exact hold v
  choose z hz h₁ h₂ using hz
  have h := accounting (z := fun v => s.ev (z v) i) hsub hd
    (fun v => hn' _ (sel i v).2) h₁ h₂
  refine le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_right (hmax i v _ (hj' v)) _) v.weight_pos.le) ?_
  exact h.trans ((add_le_add (hi z hz) hE).trans_eq (by ring))

end VojtaGVF.Switching

end Switch

section Generated
open Filter
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.Switch
namespace VojtaGVF.Switching
variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}

/-- The common field cost is constant and therefore negligible. -/
theorem generated (hh : Tendsto H u atTop) : (stage hh).GeneratedJacobianBound := by
  have hc : NegligibleFieldCost u H (fun _ => ℚ) :=
    ⟨fun _ => 1,fun _ => one_pos,fun C => hh.eventually (eventually_ge_atTop (C 1 * cost 1 ℚ))⟩
  refine Stage.generatedJacobianBound
    (separatedJacobianBound LinearForms.jointRadicalBound (stage hh) hc) (canSwitch hh) ?_
  intro I _ _ x y d n hx hm
  by_cases he : n = 1
  · subst n
    exact interpolation_one hx hm
  · cases hm with
    | monic i p monic deg coeff => exact interpolation_monic i p monic deg coeff
    | _ => exact (he rfl).elim

private lemma penalty {I : Type} (v : Place ℚ) (y : I → ℚ) :
    ArithmeticJacobian.penalty v y = Boundary.charge v y := by
  by_cases h : ∀ i, v.abv (y i) = 1
  · rw [ArithmeticJacobian.penalty_of_unit h]
    cases v with
    | inf _ => rfl
    | fin w => exact (ite_eq_left (show ∀ i, w.abv (y i) = 1 from h)).symm
  rw [ArithmeticJacobian.penalty_of_nonunit h]
  cases v with
  | inf _ => rfl
  | fin w =>
    have hw : w.e = 1 := (mul_eq_one.mp (show w.deg = 1 from w.place.rat_deg)).1
    rw [ArithmeticJacobian.step,hw,Nat.cast_one,div_one]
    exact (ite_eq_right (show ¬∀ i, w.abv (y i) = 1 from h)).symm

/-- The fixed-coefficient rational logarithmic chart estimate. Entry
point for the measured degeneration in Spectral. The selected chart
may depend on both the index and the place. -/
theorem rational : Boundary.RationalLogJacobianBound := by
  classical
  intro ι u H hh K _ alg φ ev hev hb I _ _ x hx htop b A _ _ f J hJ hn ε hε
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let ρ := (Ultrafield.germEquiv u ℚ).symm.toRingHom.comp φ
  have hρ (z) : ∀ᶠ i in u, (ρ z).rep i = ev z i := by
    have h : ρ z = Ultrafield.mk (ev z) :=
      (Ultrafield.germEquiv u ℚ).injective (by simp [ρ,hev,Ultrafield.germEquiv_mk])
    rw [h]
    exact Ultrafield.eventually_rep_mk _ _
  have hb' (z) : ∃ C, ∀ᶠ i in u, height ((ρ z).rep i) ≤ C * H i := by
    obtain ⟨C,hC⟩ := hb z
    exact ⟨C,(hC.and (hρ z)).mono fun _ h => h.2.symm ▸ h.1⟩
  have hf (a i) : f a i ≠ 0 := by
    intro hf
    exact hn a ((hJ a).trans (b.det.map_coord_zero i (by rw [hf,dlog_zero])))
  obtain ⟨ψ,hψ⟩ := RationalCharts.factors (stage hh) ρ hb'
  obtain ⟨m,hf',hJ'⟩ := RationalCharts.exists_menu ψ x hx htop b f hf J hJ hn
  have h := RationalCharts.bound m valuativeDomination (generated hh) hε
  simp only [RationalCharts.Menu.score, hJ',hf', Function.comp_apply,← hψ] at h
  filter_upwards [h,eventually_all.mpr fun a => hρ (J a),
    eventually_all.mpr fun a => eventually_all.mpr fun i => hρ (f a i)] with n hn he hf sel
  have hg := hn sel
  simpa only [stage,Place.rat_weight,one_mul,he,hf,penalty] using! hg

end VojtaGVF.Switching

end Generated
