module

public import VojtaGVF.TheoremA
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.AdelicUpperBound
public import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import all OAI.NumberTheory.Vojta.Geometry.LineBundle.Volume
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
import Mathlib.Tactic.Linarith
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionFieldExtension
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints
import OAI.NumberTheory.Vojta.Comparison.Variety
import OAI.NumberTheory.Vojta.Comparison.WeilHeight

@[expose] public section
noncomputable section

section Generic
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge
namespace VojtaGVF

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Sp K) [IsProper π] {A : X.Line} {h : X → ℝ} {r : ℕ}

include π
open TopologicalSpace

/-- A bounded-height generic family of bounded absolute degree would embed
the function field into the algebraic part of the field of germs. -/
theorem dimension_zero {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)}
    (hx : Tendsto (fun i => (x i).support) u (𝓝 (genericPoint X)))
    (hd : ∀ i, Module.finrank ℚ (F i) ≤ r)
    (ha : Big A) (hw : IsWeil A h) {B : ℝ} (hb : ∀ᶠ i in u, h (x i).support ≤ B) :
    Volume.dim X = 0 := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have ev : IsEval u (Bridge.eval x) := ⟨eval_zero hx, eval_one hx, eval_add hx, eval_mul hx⟩
  let e := (ultrahom ev).toRatAlgHom
  have halg : Algebra.IsAlgebraic ℚ X.Fn := by
    constructor
    intro a
    obtain ⟨Z,hZ,hp,n,_,C,hC⟩ := heightSpec.eval_big π hw ha (genRepr_reg a)
    have hb' : ∀ᶠ i in u, height (Bridge.eval x a i) ≤ n * B + C := by
      filter_upwards [hb,hx.eventually (hZ.isOpen_compl.mem_nhds
        (generic_avoid hZ hp))] with i hi hi'
      exact (hC (x i) hi').trans (add_le_add_left
        (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)) C)
    have he : IsAlgebraic ℚ (e a) := Sequences.algebraic_of_bounded hd hb'
    obtain ⟨p,hp,hp'⟩ := he
    refine ⟨p,hp,e.injective ?_⟩
    exact (Polynomial.aeval_algHom_apply e a p).symm.trans (hp'.trans (map_zero e).symm)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := X.Fn) K
  have h0 := (Volume.trdeg π).symm.trans trdeg_eq_zero
  exact_mod_cast h0

/-- On a positive-dimensional variety the small-height locus of points of
bounded degree is contained in a proper closed set, for any big height. -/
theorem escape (hdim : 0 < Volume.dim X) (ha : Big A) (hw : IsWeil A h)
    (r : ℕ) (B : ℝ) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z →
        Module.finrank ℚ F ≤ r → B ≤ h x.support := by
  by_contra! bad
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K X.Fn
  have := countableField X.Fn
  obtain ⟨U,hU⟩ := generic_neighbourhoods X
  choose F field nf y mem deg low using fun n =>
    bad (U n).1.carrierᶜ (U n).1.isOpen.isClosed_compl
      (fun eq => (show genericPoint X ∈ (U n).1.carrierᶜ by rw [eq]; trivial) (U n).2)
  have seq := generic_of_mem hU (x := fun i => (y i).support) (fun i => not_not.mp (mem i))
  exact hdim.ne' (dimension_zero π (seq.mono_left (Ultrafilter.of_le _))
    deg ha hw (B := B) (.of_forall fun i => (low i).le))

/-- On a positive-dimensional variety even a big height must tend
to infinity on a generic sequence of bounded absolute degree. -/
theorem generic_growth {ι : Type} {l : Filter ι} {F : ι → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)}
    (hx : Tendsto (fun i => (x i).support) l (𝓝 (genericPoint X)))
    (hd : ∀ᶠ i in l, Module.finrank ℚ (F i) ≤ r)
    (hdim : 0 < Volume.dim X) (ha : Big A) (hw : IsWeil A h) :
    Tendsto (fun i => h (x i).support) l atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  obtain ⟨Z,hZ,hp,hc⟩ := escape π hdim ha hw r c
  filter_upwards [hd,hx.eventually (hZ.isOpen_compl.mem_nhds (generic_avoid hZ hp))]
    with i hi hi' using hc (x i) hi' hi

end VojtaGVF

end Generic

section Consequences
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

/-- A countability witness is supplied here, since the spectral fibre uses
a countable family of tests. No atlas or Jacobian bound is a hypothesis. -/
theorem snc_formula (M : ReductionModel π) (snc : SNC π D)
    {f : X → ℝ} (wf : IsWeil (logCanonical π D) f)
    (hh : Tendsto H u atTop) (hb : Growth u H x) {r : ℕ}
    (hd : ∀ i, Module.finrank ℚ (F i) ≤ r)
    (hdisc : ∃ C : ℝ, ∀ᶠ i in u, logDiscr (F i) ≤ C * H i) :
    ∃ _ : Countable X.Fn, ∃ A : System u H (genericMap hx),
      ∃ g l k, Formula hx A M D (logCanonical π D) f g l k := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K X.Fn
  have := countableField X.Fn
  refine ⟨this, ?_⟩
  exact atlas_formula hx shortJacobian M snc.nc (sncAtlas snc).some wf hh hb hd hdisc

/-- A bound with an arbitrary positive coefficient and an additive
constant implies the asymptotic estimate. The filter need not be maximal. -/
theorem absorb {p : Filter ι} {a g : ι → ℝ} (hh : Tendsto H p atTop)
    (hg : ∃ c : ℝ, ∀ᶠ i in p, g i ≤ c * H i)
    (h : ∀ t : ℝ, 0 < t → ∃ C : ℝ, ∀ᶠ i in p, a i ≤ t * g i + C)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in p, a i / H i ≤ δ := by
  obtain ⟨c,hc⟩ := hg
  let t := δ / 2 / (|c|+1)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * c ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self c).trans (lt_add_one _).le) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨C,hC⟩ := h t ht
  filter_upwards [hc,hC,hh.eventually (eventually_gt_atTop 0),
    (hh.const_div_atTop C).eventually (ge_mem_nhds (half_pos hδ))] with i hi hb hp hu
  apply (div_le_iff₀ hp).mpr
  have hs := (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right ht' hp.le))
  linarith only [hb,hs,(div_le_iff₀ hp).mp hu]

variable [Smooth π] {f g : X → ℝ} {L : X.Line} {p : Filter ι}

/-- Proposition 9.1 at the level of the actual fields of evaluation.
Their absolute degrees need only be eventually bounded. -/
theorem upper (M : ReductionModel π) (nc : NC π D)
    (wf : IsWeil (logCanonical π D) f) (b : Big L) (wg : IsWeil L g)
    (hx' : Tendsto (fun i => (x i).support) p (𝓝 (genericPoint X)))
    (hh : Tendsto H p atTop) {r : ℕ} (hd : ∀ᶠ i in p, Module.finrank ℚ (F i) ≤ r)
    (hg : ∃ c : ℝ, ∀ᶠ i in p, g (x i).support ≤ c * H i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in p, (f (x i).support - (logDiscr (F i) + M.count D (x i))) / H i ≤ δ := by
  refine absorb (g := fun i => g (x i).support) hh hg ?_ hδ
  intro t ht
  obtain ⟨U,hU,_,C,hC⟩ := properBound (projective_of_jacobian shortJacobian) nc M b wf wg r ht
  refine ⟨C,?_⟩
  filter_upwards [hd,hx'.eventually (U.isOpen.mem_nhds hU)] with i hi hu
  linarith only [hC (x i) hu hi]

/-- Both integrals in (9.4) also exist on the original proper NC model.
The inequality for the original model uses the descent from SNC. -/
theorem formula (M : ReductionModel π) (nc : NC π D)
    (wf : IsWeil (logCanonical π D) f) (b : Big L) (wg : IsWeil L g)
    (hh : Tendsto H u atTop) {r : ℕ} (hd : ∀ i, Module.finrank ℚ (F i) ≤ r)
    (hg : ∃ c : ℝ, ∀ᶠ i in u, g (x i).support ≤ c * H i)
    (hdisc : ∃ C : ℝ, ∀ᶠ i in u, logDiscr (F i) ≤ C * H i) :
    ∃ _ : Countable X.Fn, ∃ A : System u H (genericMap hx),
      ∃ a l k, Formula hx A M D (logCanonical π D) f a l k := by
  let := π.spFn.toAlgebra
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  have := π.essFiniteType_spFn
  have := Algebra.EssFiniteType.comp ℚ K X.Fn
  have := countableField X.Fn
  refine ⟨this, ?_⟩
  have hb := growth_of_big hx π b wg hh hg
  obtain ⟨S,hs⟩ := Adelic.construct hh (genericMap hx) (bounded hx hb)
    (fun _ : Unit => ramCost) (fun _ => ramBudget hh hdisc)
  obtain ⟨k,hk,hfin,hcont,hr,hlim⟩ := S.discriminant hd (hs ())
  obtain ⟨l,hl⟩ := boundary_formula hx S M nc
  obtain ⟨s,hreg⟩ := (logCanonical π D).exists_frame' (genericPoint X)
  obtain ⟨m,a,_,loc,hf⟩ := weil_limit hx S π wf hreg (Pi.isUnit_iff.mp s.isUnit _)
  have ht : Tendsto (fun i => (logDiscr (F i) + M.count D (x i)) / H i) u
      (𝓝 (∫ v, ramification hx S k v + truncated hx S l v ∂S.D.μ)) := by
    unfold ramification
    rw [integral_add hr hl.integrable]
    exact (hlim.add hl.total).congr fun i => (add_div ..).symm
  refine ⟨S,a,l,k,⟨s,hreg,m,loc⟩,hl,hk,hfin,hcont,hf,hlim,ht,?_⟩
  apply sub_nonpos.mp
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rw [zero_add]
  apply le_of_tendsto (hf.sub ht)
  simpa only [sub_div] using
    (upper M nc wf b wg hx hh (Eventually.of_forall hd) hg hδ)

lemma discr_rat : logDiscr ℚ = 0 := by simp [logDiscr]

omit [Smooth π] in
/-- The rational case on a fixed SNC pair: an inequality between two
actual limits. A growth assumption on rational functions suffices. -/
theorem rational (M : ReductionModel π) (snc : SNC π D) (wf : IsWeil (logCanonical π D) f)
    {y : ι → X.pt ℚ} (hy : Tendsto (fun i => (y i).support) u (𝓝 (genericPoint X)))
    (hh : Tendsto H u atTop) (hb : Growth u H y) :
    ∃ a c : ℝ, Tendsto (fun i => f (y i).support / H i) u (𝓝 a) ∧
      Tendsto (fun i => M.count D (y i) / H i) u (𝓝 c) ∧ a ≤ c := by
  obtain ⟨_,S,a,l,k,h⟩ := snc_formula hy M snc wf hh hb (r := 1) (by simp)
    ⟨0,Eventually.of_forall fun _ => by simp [discr_rat]⟩
  exact ⟨_,_,h.lhs,by simpa only [discr_rat,zero_add] using h.rhs,h.inequality⟩

/-- The sequence version of the rational estimate, valid for every filter. -/
theorem rational_limsup (M : ReductionModel π) (nc : NC π D)
    (wf : IsWeil (logCanonical π D) f) (b : Big L) (wg : IsWeil L g)
    {y : ι → X.pt ℚ} (hy : Tendsto (fun i => (y i).support) p (𝓝 (genericPoint X)))
    (hh : Tendsto H p atTop)
    (hg : ∃ c : ℝ, ∀ᶠ i in p, g (y i).support ≤ c * H i) :
    limsup (fun i => ((f (y i).support - M.count D (y i)) / H i : ℝ) : ι → EReal) p ≤ 0 := by
  refine limsup_nonpos fun δ hδ => ?_
  simpa only [discr_rat, zero_add] using
    (upper M nc wf b wg hy hh (r := 1) (Eventually.of_forall fun _ => by simp) hg hδ)

end VojtaGVF.Model

end Consequences

section Asymptotic
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge (generic_avoid)
open scoped Classical
namespace VojtaGVF

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (π : X ⟶ sp K)
  [IsProper π] [IsIntegral X] {A : X.Modules} (hA : IsLine A) (b : Big π A)
  {g : AlgPt π → ℝ} (wg : Weil A g)

include hA b wg in
theorem escape_alg (hd : 0 < topologicalKrullDim X) (r : ℕ) (B : ℝ) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (x : AlgPt π) (P : FieldOfDefinition x),
      supp x.val ∉ Z → Module.finrank K P.F ≤ r → B ≤ g x := by
  obtain ⟨L,hL⟩ := isLine_iff_exists_representation.mp hA
  obtain ⟨g',hg',C,hC⟩ := (hL.weil.mp wg).near
  have hpos : 0 < Geometry.Volume.dim X := by
    by_contra! hn
    rw [← Geometry.Volume.coe_dim π, Nat.eq_zero_of_le_zero hn, Nat.cast_zero] at hd
    exact hd.false
  obtain ⟨Z,cl,ne,h⟩ := escape π hpos ((hL.big_iff π).mp b) hg' (r * Module.finrank ℚ K) (B+C)
  refine ⟨Z,cl,ne,fun x P hx hr => ?_⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x)] at hr
  have hs := h (points x).desc (by rw [Geometry.AlgPoint.support_desc]; exact hx)
    ((points x).rank_le hr)
  rw [Geometry.AlgPoint.support_desc] at hs
  have he : |g x - g' (points x).support| ≤ C := hC (points x)
  linarith only [hs,(abs_le.mp he).1]

variable [Smooth π] (D : X.IdealSheafData) (hD : HasNormalCrossings D)
  (M : CountingModel π) (r : ℕ) (hr : 1 ≤ r)
  {f : AlgPt π → ℝ} (wf : Weil (logCanonicalBundle π D) f)

include hD hA b wf wg hr in
/-- Strengthening in positive dimension. Heights and the requested constant
are fixed before the exceptional set is chosen. -/
theorem prescribed_constant (hd : 0 < topologicalKrullDim X) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, supp x.val ∉ Z → Module.finrank K P.F ≤ r →
        f x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * g x + C := by
  obtain ⟨Z,hZ,nZ,dZ,h⟩ :=
    truncated_height_inequality X π D hD A hA b M r hr (ε/2) (half_pos hε)
  obtain ⟨C',hc⟩ := h _ _ wf wg
  obtain ⟨W,hW,nW,hw⟩ := escape_alg π hA b wg hd r ((C'-C)/(ε/2))
  have hp : genericPoint X ∉ Z ∪ W := fun he =>
    he.elim (generic_avoid hZ nZ) (generic_avoid hW nW)
  refine ⟨Z ∪ W,hZ.union hW,fun he => hp (by rw [he]; trivial),
    dZ.trans Set.subset_union_left,fun x P hx hn => ?_⟩
  have lo := (div_le_iff₀' (half_pos hε)).mp (hw x P (fun h => hx (.inr h)) hn)
  linarith only [lo,hc x P (fun h => hx (.inl h)) hn]

end VojtaGVF

end Asymptotic
