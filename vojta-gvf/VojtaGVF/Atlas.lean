module

public import VojtaGVF.ModelCount
public import VojtaGVF.Discriminant
public import VojtaGVF.MarkedLocal
public import VojtaGVF.Spectral
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ClosedPointEstimate
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
import Mathlib.Tactic.Linarith
import Mathlib.AlgebraicGeometry.FunctionField
import OAI.NumberTheory.Vojta.Geometry.Counting.ContactIndicator
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ClosedPointEstimate
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Chart
import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback
import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Noetherian
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy

@[expose] public section
noncomputable section

section Atlas
open Filter Topology MeasureTheory AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
open scoped ENNReal
namespace VojtaGVF.Model
open Distribution Adelic Joint

variable {ι K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} [IsProper π] {B : X.Line} {D : Set X}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {x : ∀ i, X.pt (F i)}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))

variable [CharZero X.Fn] [Countable X.Fn]
variable (A : System u H (genericMap hx))

def determinant (T : Atlas B D) (a : T.A) : X.Fn :=
  T.b.det (fun i => dlog ℚ (T.f a i))

omit [Countable X.Fn] in
lemma ref_regular (T : Atlas B D) : B.RegAt (genericPoint X) T.refFrame.val := by
  obtain ⟨a,ha,_⟩ := T.cover (genericPoint X)
  have h : (1 : X.Line).RegAt (genericPoint X) (T.refFrame⁻¹ * T.frame a).val :=
    (T.ratio a).1.to𝒪
  have hi := h.inv
  rw [inv_one,mul_inv_rev,inv_inv] at hi
  exact ha.frame_iff'.mpr hi.scheme

omit [Countable X.Fn] in
lemma frame_det (T : Atlas B D) (v : Fibre u F) (a : T.A) :
    -A.log (X.atGen (T.refFrame.val * (T.frame a)⁻¹.val)) v =
      Real.log (A.abs v (determinant T a)) := by
  have he : X.atGen (T.refFrame.val * (T.frame a)⁻¹.val) = (determinant T a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    unfold determinant
    rw [← (T.ratio a).2,← map_mul,mul_mul_mul_comm,Units.mul_inv,Units.inv_mul,one_mul,map_one]
  rw [he,← A.log_abs,map_inv₀,Real.log_inv,neg_neg]

/-- Choose a logarithmic frame at the actual centre of v. Off the boundary
all coordinates are units there. Fixed-place errors disappear under
scaling. No measurable selection of charts is required. -/
theorem local_estimate (M : ReductionModel π) (hD : IsClosed D)
    (T : Atlas B D) (m : HeightMetric B) {g : Fibre u F → ℝ}
    (hg : Limits (fun z => localHeight m T.refFrame.val x z / A.D.s z) g)
    {l : C(Fibre u F,ℝ)} (hl : BoundaryFormula hx A M D l) (v : Fibre u F) :
    g v - truncated hx A l v ≤ largest (net A.asLimit T.f (determinant T) v) := by
  obtain ⟨c,hc⟩ := center π x v
  obtain ⟨a,ht,hu⟩ := T.cover c
  have he := (tendsto_nhds_unique (hg v) (frame_limit hx A m (ref_regular T)
    (Pi.isUnit_iff.mp T.refFrame.isUnit _) v hc ht)).trans (frame_det hx A T v a)
  refine le_trans ?_ (le_largest (net A.asLimit T.f (determinant T) v) a)
  rw [he]
  unfold Joint.net
  apply sub_le_sub_left
  have hx' : Tendsto (fun z : Site F => (x z.1).support) v.val (𝓝 (genericPoint X)) :=
    hx.comp v.tendsto_fst
  obtain ⟨P,hP⟩ := penalty_le_localCount countSpec M hD
    (x := fun z : Site F => x z.1) hx' hc (T.f a) hu
  have h' := (hl.local_limit v).add (fade A v P)
  rw [add_zero] at h'
  have hp := (penaltyTest A.asLimit (T.f a) (T.nonzero a)
    (X := fun j => eval x (T.f a j)) (fun j => rfl)).lim v
  refine le_of_tendsto_of_tendsto hp h' ?_
  filter_upwards [hP] with z hz
  rw [← add_div]
  exact div_le_div_of_nonneg_right hz (A.D.pos _).le

omit [CharZero X.Fn] [Countable X.Fn] in
lemma bounded (hb : Growth u H x) (a : X.Fn) :
    ∃ C : ℝ, ∀ᶠ i in u, height ((genericMap hx a).rep i) ≤ C * H i := by
  obtain ⟨C,hC⟩ := hb a
  refine ⟨C,?_⟩
  filter_upwards [hC,Ultrafield.eventually_rep_mk u (eval x a)] with i hi he
  exact he.symm ▸ hi

def ramification (k : Fibre u F → ℕ) (v : Fibre u F) :=
  (k v * gap A.asLimit v).toReal

/-- Equation (9.4), with the local frame on the left, the model on the
right, and the identification of both integrals with normalized limits.
k denotes e−1. The coefficient of each contribution is exactly one. -/
structure Formula (M : ReductionModel π) (D : Set X) (B : X.Line) (f : X → ℝ)
    (g l : C(Fibre u F,ℝ)) (k : C(Fibre u F,ℕ)) : Prop where
  metric : ∃ s : X.Rawˣ, B.RegAt (genericPoint X) s.val ∧ ∃ m : HeightMetric B,
    Limits (fun z => localHeight m s.val x z / A.D.s z) g
  boundary : BoundaryFormula hx A M D l
  index : ∀ v : Fibre u F, ∀ᶠ z in (v.val : Filter (Site F)), excess z.2 = k v
  finite : ∀ v, k v * gap A.asLimit v ≠ ∞
  continuous : Continuous (ramification hx A k)
  lhs : Tendsto (fun i => f (x i).support / H i) u (𝓝 (∫ v, g v ∂A.D.μ))
  disc : Tendsto (fun i => logDiscr (F i) / H i) u (𝓝 (∫ v, ramification hx A k v ∂A.D.μ))
  rhs : Tendsto (fun i => (logDiscr (F i) + M.count D (x i)) / H i) u
    (𝓝 (∫ v, ramification hx A k v + truncated hx A l v ∂A.D.μ))
  inequality : (∫ v, g v ∂A.D.μ) ≤ ∫ v, ramification hx A k v + truncated hx A l v ∂A.D.μ

set_option maxHeartbeats 600000 in
theorem atlas_formula [Algebra.EssFiniteType ℚ X.Fn]
    (jac : BoundedDegreeJacobianBound) (M : ReductionModel π) (nc : NC π D)
    (T : Atlas B D) {f : X → ℝ} (wf : IsWeil B f) (hh : Tendsto H u atTop)
    (hb : Growth u H x) {r : ℕ} (hd : ∀ i, Module.finrank ℚ (F i) ≤ r)
    (hdisc : ∃ C : ℝ, ∀ᶠ i in u, logDiscr (F i) ≤ C * H i) :
    ∃ A : System u H (genericMap hx), ∃ g l k, Formula hx A M D B f g l k := by
  obtain ⟨S,hs⟩ := Adelic.construct hh (genericMap hx) (bounded hx hb)
    (fun _ : Unit => ramCost) (fun _ => ramBudget hh hdisc)
  obtain ⟨k,hk,hfin,hcont,hr,hlim⟩ := S.discriminant hd (hs ())
  obtain ⟨l,hl⟩ := boundary_formula hx S M nc
  obtain ⟨m,g,hg,loc,hf⟩ := weil_limit hx S π wf (ref_regular T) (Pi.isUnit_iff.mp T.refFrame.isUnit _)
  refine ⟨S,g,l,k,⟨T.refFrame,ref_regular T,m,loc⟩,hl,hk,hfin,hcont,hf,hlim,?_,?_⟩
  · unfold ramification
    rw [integral_add hr hl.integrable]
    exact (hlim.add hl.total).congr fun i => (add_div ..).symm
  · have hev : IsEval u (eval x) := ⟨eval_zero hx,eval_one hx,eval_add hx,eval_mul hx⟩
    obtain ⟨hi,h⟩ := bestIntegral S.asLimit jac hev (fun _ => rfl) ⟨r,hd⟩ hh hb
      T.b T.f T.nonzero (determinant T) (fun _ => rfl) T.det_ne_zero hlim
    unfold ramification
    rw [integral_add hr hl.integrable, ← sub_le_iff_le_add, ← integral_sub hg hl.integrable]
    exact le_trans (integral_mono (hg.sub hl.integrable) hi
      (local_estimate hx S M nc.isClosed T m loc hl)) h

end VojtaGVF.Model

end Atlas

section Neighbourhoods
open Filter Topology AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.NumberTheory.Vojta.Geometry
namespace VojtaGVF

variable {X : Scheme.{0}} [IsIntegral X]

/-- A single affine open suffices. Enumerate its principal neighbourhoods
of the generic point and take successive finite intersections. -/
theorem generic_neighbourhoods (X : Scheme.{0}) [IsIntegral X] [Countable X.Fn] :
    ∃ U : ℕ → @OpenNhds X.toTopCat (genericPoint X), Tendsto U atTop atBot := by
  obtain ⟨W,hW,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Countable Γ(X,W) := Function.Injective.countable
    (β := X.Fn) (germ_injective_of_isIntegral X (genericPoint X) hx)
  let T := {a : Γ(X,W) // genericPoint X ∈ X.basicOpen a}
  have : Nonempty T := ⟨⟨1,by rwa [X.basicOpen_one]⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat T
  let B (n : ℕ) : @OpenNhds X.toTopCat (genericPoint X) := ⟨X.basicOpen (e n).val,(e n).property⟩
  refine ⟨fun n => (Finset.range (n+1)).inf B, tendsto_atBot.mpr fun V => ?_⟩
  obtain ⟨a,ha,hg⟩ := hW.exists_basicOpen_le (V := V.val) ⟨_,V.property⟩ hx
  obtain ⟨m,hm⟩ := he ⟨a,hg⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have hl : B m ≤ V := by unfold B; rw [hm]; exact ha
  exact le_trans (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_add_one_of_le hn))) hl

theorem generic_of_mem {U : ℕ → @OpenNhds X.toTopCat (genericPoint X)}
    (ht : Tendsto U atTop atBot) {x : ℕ → X} (hx : ∀ i, x i ∈ (U i).val) :
    Tendsto x atTop (𝓝 (genericPoint X)) := by
  intro S hS
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp hS
  change ∀ᶠ i in atTop, x i ∈ S
  filter_upwards [ht.eventually (eventually_le_atBot ⟨⟨W,ho⟩,hw⟩)]
    with i hi using hW (hi (hx i))

end VojtaGVF

end Neighbourhoods

section Counterexample
open Filter Topology MeasureTheory AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
open scoped ENNReal
namespace VojtaGVF.Model
open Distribution Adelic Joint

variable {ι K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} [IsProper π] {B : X.Line} {D : Set X}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {x : ∀ i, X.pt (F i)}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))

include hx in
/-- The discriminant is controlled on the putative counterexamples.
No uniform discriminant estimate for arbitrary sequences is assumed. -/
theorem atlas_upper [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (jac : BoundedDegreeJacobianBound) (M : ReductionModel π) (nc : NC π D)
    (T : Atlas B D) {f : X → ℝ} (wf : IsWeil B f) (hh : Tendsto H u atTop)
    (hb : Growth u H x) {r : ℕ} (hd : ∀ i, Module.finrank ℚ (F i) ≤ r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in u, f (x i).support ≤ logDiscr (F i) + M.count D (x i) + δ * H i := by
  have := countableField X.Fn
  by_contra bad
  rw [not_eventually, Ultrafilter.frequently_iff_eventually] at bad
  push Not at bad
  have hp := hh.eventually (eventually_gt_atTop 0)
  have hdisc : ∃ C : ℝ, ∀ᶠ i in u, logDiscr (F i) ≤ C * H i := by
    obtain ⟨S⟩ := Adelic.ordinary hh (genericMap hx) (bounded hx hb)
    obtain ⟨m,g,_,_,hf⟩ := weil_limit hx S π wf (ref_regular T)
      (Pi.isUnit_iff.mp T.refFrame.isUnit _)
    refine ⟨(∫ v, g v ∂S.D.μ) + 1, ?_⟩
    filter_upwards [bad,hf.eventually_lt_const (lt_add_one _),hp] with i hi hf' hi'
    linarith only [hi,(div_lt_iff₀ hi').mp hf',M.count_nonneg D (x i),mul_pos hδ hi']
  obtain ⟨A,g,l,k,h⟩ := atlas_formula hx jac M nc T wf hh hb hd hdisc
  have ht := h.lhs.sub h.rhs
  have pos := (sub_nonpos.mpr h.inequality).trans_lt hδ
  obtain ⟨i,hi,ha,hi'⟩ := (bad.and ((ht.eventually_lt_const pos).and hp)).exists
  rw [← sub_div,div_lt_iff₀ hi'] at ha
  linarith only [hi,ha]

open TopologicalSpace

omit [IsProper π] in
/-- Equation (1.1). All the points can be selected before an ultrafilter
is chosen. At stage n the excess over the proposed bound exceeds n. -/
theorem countersequence [Countable X.Fn] (M : ReductionModel π) (nc : NC π D)
    {hB hL : X → ℝ} {r : ℕ} {ε : ℝ} (h : ¬ Bound M D hB hL r ε) :
    ∃ (E : ℕ → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, NumberField (E i))
      (y : ∀ i, X.pt (E i)),
      Tendsto (fun i => (y i).support) atTop (𝓝 (genericPoint X)) ∧
      (∀ i, (y i).support ∉ D) ∧ (∀ i, Module.finrank ℚ (E i) ≤ r) ∧
      ∀ i, logDiscr (E i) + M.count D (y i) + ε * hL (y i).support + i < hB (y i).support := by
  unfold Bound at h
  push Not at h
  have hg := generic_avoid nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  obtain ⟨U,hU⟩ := generic_neighbourhoods X
  let W (n : ℕ) : X.Opens := (U n).val ⊓ ⟨Dᶜ,nc.isClosed.isOpen_compl⟩
  choose E field nf y mem deg gap using fun n =>
    h (W n) ⟨(U n).property,hg⟩ (fun _ h => h.2) n
  exact ⟨E,field,nf,y,generic_of_mem hU (fun i => (mem i).1),fun i => (mem i).2,deg,gap⟩

/-- Exclude the actual sequence from §1. The scale hL + n/ε works also
in dimension zero and for big heights which need not be positive everywhere. -/
theorem bound_of_generic [Countable X.Fn]
    (M : ReductionModel π) (nc : NC π D)
    {L : X.Line} (b : Big L) {hB hL : X → ℝ} (wL : IsWeil L hL)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε)
    (upper : ∀ {E : ℕ → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
      {y : ∀ i, X.pt (E i)} {p : Ultrafilter ℕ} {H : ℕ → ℝ},
      Tendsto (fun i => (y i).support) p (𝓝 (genericPoint X)) →
      (∀ i, Module.finrank ℚ (E i) ≤ r) → Tendsto H p atTop →
      (∃ c : ℝ, ∀ᶠ i in p, hL (y i).support ≤ c * H i) →
      ∀ᶠ i in p, hB (y i).support ≤ logDiscr (E i) + M.count D (y i) + ε * H i) :
    Bound M D hB hL r ε := by
  by_contra bad
  obtain ⟨E,field,nf,y,seq,_,deg,gap⟩ := countersequence M nc bad
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have gen := seq.mono_left hu
  let t (i : ℕ) := (i:ℝ) / ε
  have tt : Tendsto t p atTop :=
    (tendsto_natCast_atTop_atTop.atTop_div_const hε).mono_left hu
  let H := fun i => hL (y i).support + t i
  have avoid (Z : Set X) (hc : IsClosed Z) (hn : Z ≠ Set.univ) :
      ∀ᶠ i in p, (y i).support ∉ Z :=
    gen.eventually (hc.isOpen_compl.mem_nhds (generic_avoid hc hn))
  have hH : Tendsto H p atTop := by
    obtain ⟨Z,hc,hn,c,lo⟩ := heightSpec.lower_big π wL b
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ c tt)
    filter_upwards [avoid Z hc hn] with i hi
    exact add_le_add_left (lo _ hi) _
  have hb : ∃ c : ℝ, ∀ᶠ i in p, hL (y i).support ≤ c * H i := by
    refine ⟨1,?_⟩
    filter_upwards [tt.eventually (eventually_ge_atTop 0)] with i hi
    rw [one_mul]
    exact le_add_of_nonneg_right hi
  obtain ⟨i,hi⟩ := (upper gen deg hH hb).exists
  unfold H t at hi
  rw [mul_add,mul_div_cancel₀ _ hε.ne'] at hi
  exact (gap i).not_ge (by linarith only [hi])

theorem bound_atlas [CharZero X.Fn] [Algebra.EssFiniteType ℚ X.Fn]
    (jac : BoundedDegreeJacobianBound) (M : ReductionModel π) (nc : NC π D)
    (T : Atlas B D) {L : X.Line} (b : Big L) {hB hL : X → ℝ}
    (wB : IsWeil B hB) (wL : IsWeil L hL)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hB hL r ε := by
  have := countableField X.Fn
  apply bound_of_generic M nc b wL r hε
  intro E _ _ y p H gen deg hH hb
  exact atlas_upper gen jac M nc T wB hH (growth_of_big gen π b wL hH hb) deg hε

end VojtaGVF.Model

end Counterexample

/-!
We reuse the geometric steps of OAI's ArithmeticJacobian.ClosedPointEstimate:
the generator theorem, resolution and pushforward. Between them we apply
the integral calculation and the generic contradiction in Counterexample.
-/
section Descent
open Filter Topology MeasureTheory AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
open scoped ENNReal
namespace VojtaGVF.Model
open Distribution Adelic Joint

variable {ι K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  {π : X ⟶ Sp K} [IsProper π] {B : X.Line} {D : Set X}
  {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {x : ∀ i, X.pt (F i)}
  (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))

theorem sncAtlas [CharZero X.Fn] (snc : SNC π D) :
    Nonempty (Atlas (logCanonical π D) D) := by
  have := snc.smooth
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K X.Fn
  have := isNoetherian_of_finiteType π
  obtain ⟨n,d,s,hn,hs,det⟩ := chartGeneratorThm snc
  apply atlas_of_relative n d s hs
  intro c
  obtain ⟨z,hz⟩ := snc.exists_logChart c (hn c)
  obtain ⟨u,hu,he⟩ := det c z hz
  exact ⟨X.toFn c ∘ z, u, hz.toFn_ne_zero, hu, he,
    fun hc i => exists_raw_unit (hz.isUnit_off snc.isClosed hc i)⟩

theorem sncBound (jac : BoundedDegreeJacobianBound) (snc : SNC π D) (M : ReductionModel π)
    {A : X.Line} (b : Big A) {hK hA : X → ℝ}
    (wK : IsWeil (logCanonical π D) hK) (wA : IsWeil A hA)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hK hA r ε := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K X.Fn
  exact bound_atlas jac M snc.nc (sncAtlas snc).some b wK wA r hε

/-- Common input for the descent from projective SNC to proper NC pairs. -/
def ProjectiveBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {Y : Scheme.{0}} [IsIntegral Y]
    {q : Y ⟶ Sp K} [IsProjective q] {T : Set Y}, SNC q T →
    ∀ (R : ReductionModel q) {A : Y.Line}, Big A →
    ∀ {f g : Y → ℝ}, IsWeil (logCanonical q T) f → IsWeil A g →
    ∀ (r : ℕ) {ε : ℝ}, 0 < ε → Bound R T f g r ε

theorem projective_of_jacobian (jac : BoundedDegreeJacobianBound) : ProjectiveBound := by
  intro K _ _ Y _ q _ T snc R A b f g wf wg r ε hε
  have := IsProjective.isProper q
  exact sncBound jac snc R b wf wg r hε

theorem properBound (pr : ProjectiveBound) [Smooth π]
    (nc : NC π D) (M : ReductionModel π)
    {A : X.Line} (b : Big A) {hK hA : X → ℝ}
    (wK : IsWeil (logCanonical π D) hK) (wA : IsWeil A hA)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : Bound M D hK hA r ε := by
  have := isNoetherian_of_finiteType π
  obtain ⟨Y,f,_,_,bir,snc⟩ :=
    exists_resolves π nc.isClosed (Set.nonempty_compl.mp nc.dense_compl.nonempty)
  have := snc.smooth
  have := IsProjective.isProper (f ≫ π)
  have := IsProper.of_comp f π
  obtain ⟨s,hs,hu⟩ := canonicalSpec.discrepancy f nc snc (constRdim _) (constRdim _)
  obtain ⟨g,wg⟩ := heightSpec.exists_height (f ≫ π) (logCanonical (f ≫ π) (f ⁻¹' D))
  obtain ⟨N⟩ := countSpec.exists_model (f ≫ π)
  exact push_bound heightSpec countSpec nc M bir N hs (fun z hz => hu z (etaleAt hz)) wK wg
    (pr snc N (b.pull_birat bir) wg (heightSpec.pull wA f) r hε)

theorem closed (pr : ProjectiveBound) : ClosedPointTruncatedBound := by
  intro K _ _ X π _ _ _ D nc M A b hK hA wK wA r _ ε hε
  obtain ⟨U,hU,hD,c,ineq⟩ := properBound pr nc M b wK wA (r * Module.finrank ℚ K) hε
  exact ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl, Set.nonempty_compl.mp ⟨_,not_not.mpr hU⟩,
    (fun _ hz hu => hD hu hz), c, fun x _ hx => ineq x (not_not.mp hx)⟩

end VojtaGVF.Model

end Descent
