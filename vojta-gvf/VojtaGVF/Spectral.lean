module

public import VojtaGVF.Marker
public import VojtaGVF.MarkedLocal
public import VojtaGVF.Switch
public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
public import OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
import OAI.NumberTheory.Transcendence.Geo.Wedge.Basis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry

@[expose] public section
noncomputable section

namespace VojtaGVF

open Filter MeasureTheory Module
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
section
open IntermediateField

theorem countableField (E : Type) [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E] :
    Countable E := by
  obtain ⟨s, hs⟩ := fg_top ℚ E
  have ht := cardinalMk_adjoin_le ℚ (s : Set E)
  rw [hs, Cardinal.mk_congr topEquiv.toEquiv] at ht
  exact Cardinal.mk_le_aleph0_iff.mp (ht.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

end

/-- The regular spectral measure supplies all of the OAI rational-image tests. -/
theorem measuredLimit (r : Boundary.RationalLogJacobianBound) : ArithmeticLimitTheorem := by
  intro ι F _ _ u h N _ _ φ hl bd
  obtain ⟨A⟩ := Adelic.ordinary hl φ bd
  exact ⟨A.asLimit, fun σ hσ =>
    ⟨A.asLimit.steps σ hσ, A.asLimit.logJac r hl bd σ hσ⟩⟩

namespace Joint
open OAI.NumberTheory.Transcendence
open Adelic Sequences Cotangent
open scoped ENNReal
open Topology

variable {ι I K E A : Type}
  [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Q u}
  [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
  (L : ArithmeticLimit u H (Rational ι) φ)
  (b : Basis I K Ω[K⁄ℚ]) (f : A → I → K) (J : A → K)

local notation "θ" => algebraMap K E

omit [DecidableEq I] [CharZero E] in
private lemma tick {x : I → E} (hx : ∀ i, x i ≠ 0) (v : L.V)
    (hv : 0 < L.τ v) (h : ¬ ∀ i, L.G.abs v (x i) = 1) :
    L.τ v ≤ cutoff (amplitude fun i => Real.log (L.G.abs v (x i))) (gap L v) := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hc := (L.ticks_rational (rationalImage φ) v (x i)).le_abs_log
    ((L.G.abs v).pos (hx i)) hi
  unfold cutoff
  rcases min_choice (ENNReal.ofReal (amplitude fun i => Real.log (L.G.abs v (x i))))
    (gap L v) with e|e <;> rw [e]
  · rw [ENNReal.toReal_ofReal (amplitude_nonneg _)]
    exact hc.trans (le_amplitude (fun j => Real.log (L.G.abs v (x j))) i)
  · exact (price_eq L v hv).symm.le

omit [Fintype A] [Nonempty A] in
private lemma wedge_change (e : I ≃ Fin (Fintype.card I)) (a : A)
    (hJ : J a = b.det (fun i => dlog ℚ (f a i))) :
    Wedge.wedge K _ (fun i => dlog ℚ (f a (e.symm i))) =
      J a • Wedge.wedge K _ (b.reindex e) := by
  rw [hJ,← Wedge.volume_smul (b.reindex e) (Wedge.wedge K _ _),Wedge.volume_wedge,
    Basis.det_reindex]
  simp [Function.comp_def]

/-- At each place choose the largest local score. All charts share one
squarefree marker, even when several coordinates specialize to nonunits. -/
theorem chart_tensor (hf : ∀ a i, f a i ≠ 0)
    (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i))) (hn : ∀ a, J a ≠ 0)
    {t : E} (hp : Pins L t (fun p : A × I => θ (f p.1 p.2)))
    (v : L.V) {d : Fin (Fintype.card I) → Tangent E} (hd : ∀ i, Ball L v (d i)) :
    L.G.abs v (tensor E (b.reindex (Fintype.equivFin I)) d) ≤
      Real.exp (-largest (net L (fun a => θ ∘ f a) (θ ∘ J) v)) := by
  obtain ⟨a,ha⟩ := largest_eq (net L (fun a => θ ∘ f a) (θ ∘ J) v)
  let e := Fintype.equivFin I
  have hf' (i) := (map_ne_zero θ).mpr (hf a i)
  let q := cutoff (amplitude fun i => Real.log (L.G.abs v (θ (f a i)))) (gap L v)
  have hw := wedge_le L v hd (fun i => f a (e.symm i)) (q := q) ENNReal.toReal_nonneg
    (t := t) (fun hv hu => by
      obtain ⟨j,hj⟩ := not_forall.mp hu
      exact ⟨hp v hv (a,e.symm j) (hf' _) hj,tick L hf' v hv (fun h => hj (h _))⟩)
  rw [wedge_change b f J e a (hJ a),LinearMap.map_smulₛₗ,smul_eq_mul,map_mul] at hw
  rw [ha, tensor_apply]
  change _ ≤ Real.exp (-(Real.log (L.G.abs v (θ (J a))) - q))
  have hn' := (L.G.abs v).pos ((map_ne_zero θ).mpr (hn a))
  rw [neg_sub,Real.exp_sub,Real.exp_log hn',le_div_iff₀ hn',mul_comm]
  exact hw

omit [CharZero K] [CharZero E] [DecidableEq I] in
private lemma net_test (g : A → I → E) (j : A → E) (hg : ∀ a i, g a i ≠ 0)
    {X : A → I → ι → ℚ} {Y : A → ι → ℚ}
    (hX : ∀ a i, Ultrafield.mk (X a i) = φ (g a i)) (hY : ∀ a, Ultrafield.mk (Y a) = φ (j a)) :
    Test L (fun z => largest (fun a =>
      Real.log (z.2.abv (Y a z.1)) - penalty z.2 (fun i => X a i z.1)))
      (fun v => largest (net L g j v)) :=
  Test.sup fun a => (Test.log L (hY a)).sub (penaltyTest L (g a) (hg a) (hX a))

variable [Algebra.EssFiniteType ℚ K]

/-- Over rational sequences only rational function fields are necessary
as arithmetic inputs. Enlarge the given field by a marker, apply the
tensor bound to the top wedge and compare the two integrals via the
same finite-stage test. Neither conjugates nor a degree bound enter. -/
theorem bestRational {ψ : K →+* Q u} (M : ArithmeticLimit u H (Rational ι) ψ)
    (hh : Tendsto H u atTop)
    (hb : ∀ a, ∃ C, ∀ᶠ i in u, height ((ψ a).rep i) ≤ C * H i)
    (b : Basis I K Ω[K⁄ℚ]) (f : A → I → K) (hf : ∀ a i, f a i ≠ 0)
    (J : A → K) (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i))) (hn : ∀ a, J a ≠ 0) :
    Integrable (fun v => largest (net M f J v)) M.G.μ ∧
      (∫ v, largest (net M f J v) ∂M.G.μ) ≤ 0 := by
  let g : K →+* Global.L (Rational ι) hh :=
    ψ.codRestrict _ (fun a => Ultrafield.mem_bddHeight.mpr (hb a))
  let x (p : A × I) := f p.1 p.2
  obtain ⟨F,hF,α,hα,t,r,hr,hp⟩ := enlarge g x
  let := α.toAlgebra
  let η := (Ultrafield.bddHeight hh).subtype.comp F.val.toRingHom
  have := countableField F
  obtain ⟨L,hL⟩ := measuredLimit Switching.rational u H (Rational ι) η hh
    (fun a => Ultrafield.mem_bddHeight.mp a.val.property)
  have he (a) : Ultrafield.mk (ψ a).rep = η (α a) :=
    (Ultrafield.mk_rep _).trans (congrArg Subtype.val (hα a).symm)
  have pin : Pins L t (fun p : A × I => α (x p)) :=
    pins L (r := r) (X := fun j => (ψ (x j)).rep) hr (fun i => he _) hp
  obtain ⟨hi,ht⟩ := (net_test M f J hf
    (fun _ _ => Ultrafield.mk_rep _) (fun _ => Ultrafield.mk_rep _)).integral
  obtain ⟨hi',ht'⟩ := (net_test L (fun a => α ∘ f a) (α ∘ J)
    (fun a i => (map_ne_zero α).mpr (hf a i)) (fun a i => he (f a i))
    (fun a => he (J a))).integral
  refine ⟨hi,?_⟩
  rw [tendsto_nhds_unique ht ht']
  have : FiniteDimensional F (Tangent F) :=
    FiniteDimensional.of_injective (dual F).toLinearMap (dual F).injective
  obtain ⟨steps,jac⟩ := hL (RingHom.id F) (rationalImage η)
  have h := tensorBound InvariantTheory.tensorPrinciple dlogIsometry F L.V ℚ
    (ArithmeticLimit.restrict L.G (RingHom.id F)) L.τ (.of_forall (rational_le L)) steps jac
    _ (tensor F (b.reindex (Fintype.equivFin I)))
    (tensor_ne _ (Basis.linearIndependent _)) _ hi'.neg
    (.of_forall fun v d hd => chart_tensor L b f J hf hJ hn pin v hd)
  change 0 ≤ ∫ v, -largest (net L (fun a => α ∘ f a) (α ∘ J) v) ∂L.G.μ at h
  rwa [integral_neg,neg_nonneg] at h

end Joint

namespace Joint
open scoped ENNReal
variable {ι E : Type} [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E]
  {u : Ultrafilter ι} {H : ι → ℝ} {φ : E →+* Ultrafield u (fun _ => ℚ)}
  (L : ArithmeticLimit u H (fun _ => ℚ) φ)

/-- Rational charts over any finitely generated field in the bounded-height
sequences. The maximal Jacobian is estimated against a single joint count. -/
theorem chartIntegral (hh : Tendsto H u atTop)
    (hb : ∀ x, ∃ C, ∀ᶠ i in u, height ((φ x).rep i) ≤ C * H i)
    {I A : Type} [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I]
    (b : Basis I E Ω[E⁄ℚ]) (f : A → I → E) (hf : ∀ a i, f a i ≠ 0)
    (J : A → E) (hJ : ∀ a, J a = b.det (fun i => dlog ℚ (f a i))) (hn : ∀ a, J a ≠ 0) :
    (∫ v, largest (fun a => Real.log (L.G.abs v (J a))) ∂L.G.μ) ≤
      ∫ v, cutoff (jointLog L f v) (gap L v) ∂L.G.μ := by
  obtain ⟨hi,ht⟩ := bestRational L hh hb b f hf J hJ hn
  have hj := (Test.sup (fun a => Test.log L (Ultrafield.mk_rep (φ (J a))))).integral.1
  have hp := (jointPenalty L (fun p : A × I => f p.1 p.2) (fun p => hf p.1 p.2)
    (fun p => Ultrafield.mk_rep (φ (f p.1 p.2)))).1
  unfold jointLog
  rw [← sub_nonpos, ← integral_sub hj hp]
  refine le_trans (integral_mono (hj.sub hp) hi fun v => ?_) ht
  obtain ⟨a,ha⟩ := largest_eq (fun a => Real.log (L.G.abs v (J a)))
  refine le_trans ?_ (le_largest (net L f J v) a)
  rw [ha,net]
  apply sub_le_sub_left
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left ..))
  refine min_le_min ?_ le_rfl
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sup'_le _ _ ?_
  rintro (_|j) _
  · exact amplitude_nonneg _
  · exact le_amplitude (fun p : A × I => Real.log (L.G.abs v (f p.1 p.2))) (a,j)

end Joint

end VojtaGVF
