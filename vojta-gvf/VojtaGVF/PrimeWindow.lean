module
public import VojtaGVF.Multiplicity
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

namespace VojtaGVF.Distribution
open scoped ENNReal

variable {ι : Type} {α β : ι → Type} {u : Ultrafilter ι}
local notation "Site" => Σ i, α i

/-- Functoriality of the Stone space. -/
theorem continuous_map {A B : Type} (f : A → B) : Continuous (Ultrafilter.map f) := by
  refine (continuous_ultrafilter_extend (pure ∘ f)).congr fun v => ?_
  exact ultrafilter_extend_eq_iff.mpr ((v.map f).tendsto_pure_self.comp tendsto_map)

/-- The extension of an injection has clopen image. -/
theorem stone_embedding {A B : Type} {f : A → B} (hf : Function.Injective f) :
    IsClosedEmbedding (Ultrafilter.map f) ∧
      range (Ultrafilter.map f) = {v | range f ∈ v} ∧ IsClopen (range (Ultrafilter.map f)) := by
  have he : range (Ultrafilter.map f) = {v | range f ∈ v} := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall (f := (w : Filter A)) (fun a => show f a ∈ range f from ⟨a,rfl⟩))
    · intro h
      exact ⟨v.comap hf h,Ultrafilter.coe_injective (Filter.map_comap_of_mem h)⟩
  refine ⟨(continuous_map f).isClosedEmbedding ?_,he,?_⟩
  · exact fun _ _ h => Ultrafilter.coe_injective
      (Filter.map_injective hf (congrArg Ultrafilter.toFilter h))
  rw [he]
  exact ⟨ultrafilter_isClosed_basic _,ultrafilter_isOpen_basic _⟩

/-- Extend a bounded observable even over the empty index set. -/
theorem bounded_extension {A : Type} {f : A → ℝ} {C : ℝ} (h : ∀ z, |f z| ≤ C) :
    ∃ g : C(Ultrafilter A,ℝ), ∀ z, g (pure z) = f z := by
  let t : A → Icc (-C) C := fun z => ⟨_,abs_le.mp (h z)⟩
  refine ⟨⟨fun v => (Ultrafilter.extend t v).val,
    continuous_subtype_val.comp (continuous_ultrafilter_extend t)⟩,fun z => ?_⟩
  exact congrArg Subtype.val (ultrafilter_extend_pure t z)

local instance {A : Type} : MeasurableSpace (Ultrafilter A) := borel _
local instance {A : Type} : BorelSpace (Ultrafilter A) := ⟨rfl⟩

local instance : MeasurableSpace (Spot u α) := borel _
local instance : BorelSpace (Spot u α) := ⟨rfl⟩

namespace Mass

variable (M : Mass u α)

/-- Measure on β(∐ αᵢ), concentrated on the fibre over u. -/
def stone : Measure (Ultrafilter (Site)) := M.μ.map Subtype.val

instance : IsFiniteMeasure M.stone := by unfold stone; infer_instance

instance : M.stone.Regular := by
  have h : M.stone.InnerRegular := Measure.InnerRegular.map_of_continuous continuous_subtype_val
  infer_instance

theorem support : M.stone.support ⊆ {v | v.map Sigma.fst = u} := by
  apply Measure.support_subset_of_isClosed (closed u α)
  apply (ae_map_iff continuous_subtype_val.measurable.aemeasurable
    (closed u α).measurableSet).mpr
  exact .of_forall fun v => v.property

theorem stone_limit (g : C(Ultrafilter (Site),ℝ)) :
    Tendsto (M.mean (fun z => g (pure z))) u (𝓝 (∫ v, g v ∂M.stone)) := by
  rw [stone,integral_map continuous_subtype_val.measurable.aemeasurable
    g.continuous.aestronglyMeasurable]
  exact M.limit (g := ⟨_,g.continuous.comp continuous_subtype_val⟩)
    (fun v => (g.continuous.tendsto _).comp v.val.tendsto_pure_self)

/-- Inclusion of windows. This is equality of Borel measures on the
larger Stone space, with both spaces built from their own index sets. -/
theorem stone_restrict (N : Mass u β) (f : ∀ i, α i → β i)
    (hi : ∀ i, Function.Injective (f i))
    (hw : ∀ i x, M.w ⟨i,x⟩ = N.w ⟨i,f i x⟩) :
    let j := fun z : Site => (⟨z.1, f z.1 z.2⟩ : Σ i, β i)
    M.stone.map (Ultrafilter.map j) = N.stone.restrict {v | range j ∈ v} := by
  intro j
  have hc : IsClopen {v : Ultrafilter (Σ i, β i) | range j ∈ v} :=
    ⟨ultrafilter_isClosed_basic _,ultrafilter_isOpen_basic _⟩
  have : (M.stone.map (Ultrafilter.map j)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (continuous_map j)
  have : (N.stone.restrict {v | range j ∈ v}).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  erw [integral_map (continuous_map j).measurable.aemeasurable g.continuous.aestronglyMeasurable,
    ← integral_indicator hc.isClosed.measurableSet]
  refine tendsto_nhds_unique (M.stone_limit (g.toContinuousMap.comp ⟨_,continuous_map j⟩))
    ((N.stone_limit ⟨_,hc.continuous_indicator g.continuous⟩).congr fun i => ?_)
  let G (z : Σ i, β i) :=
    ({v : Ultrafilter (Σ i, β i) | range j ∈ v} : Set _).indicator (⇑g) (pure z)
  have hs : Function.support (fun y => N.w ⟨i,y⟩ * G ⟨i,y⟩) ⊆ range (f i) := by
    intro y hy
    suffices (⟨i,y⟩ : Σ i, β i) ∈ range j by
      obtain ⟨⟨k,x⟩,he⟩ := this
      obtain ⟨rfl,h⟩ := Sigma.mk.inj he
      exact ⟨x,eq_of_heq h⟩
    by_contra hn
    have hn' : pure (⟨i,y⟩ : Σ i, β i) ∉ {v : Ultrafilter (Σ i, β i) | range j ∈ v} := hn
    exact hy (by simp only [G,indicator_of_notMem hn',mul_zero])
  refine ((hi i).tsum_eq hs).symm.trans (tsum_congr fun x => ?_)
  have hx : (⟨i,f i x⟩ : Σ i, β i) ∈ range j := ⟨⟨i,x⟩,rfl⟩
  simp only [G,indicator_of_mem (show pure (⟨i,f i x⟩ : Σ i, β i) ∈
    {v : Ultrafilter (Σ i, β i) | range j ∈ v} from hx),hw,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,Ultrafilter.map_pure]
  rfl

end Mass

namespace PrimeWindow

variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (B : ∀ i, Finset (FinPlace (F i))) {H : ι → ℝ}

abbrev Index := Σ i, ↥(B i)

abbrev place (z : Index B) : Place (F z.1) := z.2.val.place

abbrev component := Places.family (F := fun z : Index B => F z.1) (place B)
  (fun z => ArithmeticJacobian.step_fin_pos z.2.val)

/-- The ring of uniformly bounded sections with all valuation steps
normalized to one, before passing to the measured fibre. -/
abbrev ring := bounded (component B)

open scoped Bounded in
theorem complete [Nonempty (Index B)] : CompleteSpace (ring B) :=
  Bounded.complete (fun z : Index B =>
    (Places.scaled (place B z) (ArithmeticJacobian.step_fin_pos z.2.val)).Completion)

def spectrum : Ultrafilter (Index B) ≃ₜ Bounded.Spectrum (component B) :=
  Bounded.spectrumHomeomorph _

lemma mesh (v : Ultrafilter (Index B)) :
    Bounded.Mesh (component B) v 1 1 where
  nonneg _ := zero_le_one
  pos _ := zero_lt_one
  lower z x hp hx := by
    have h := Places.local_lower (place B z) (ArithmeticJacobian.step_fin_pos z.2.val) x hp hx
    rwa [div_self (ArithmeticJacobian.step_fin_pos z.2.val).ne'] at h
  realize z := by
    have hs := ArithmeticJacobian.step_fin_pos z.2.val
    obtain ⟨x,hx⟩ := Places.available_realized (place B z) hs
    have he : Places.available (place B z) (ArithmeticJacobian.step (place B z)) = 1 :=
      div_self hs.ne'
    rw [he] at hx
    exact ⟨Places.into (place B z) hs x,(Places.into_norm ..).trans hx⟩
  error := by simp

theorem unit_step (v : Ultrafilter (Index B)) :
    gamma (Bounded.H (component B) v) = 1 := by
  have h := Bounded.gamma_limit (mesh B v)
  exact tendsto_nhds_unique h (by simp)

def cost {K : Type} [Field K] [NumberField K] (w : FinPlace K) : ℝ :=
  Real.log (w.asIdeal.absNorm : ℝ) / Module.finrank ℚ K

lemma cost_pos {K : Type} [Field K] [NumberField K] (w : FinPlace K) : 0 < cost w := by
  rw [cost,← ArithmeticJacobian.weight_mul_step]
  exact mul_pos w.place.weight_pos (ArithmeticJacobian.step_fin_pos w)

/-- An asymptotic upper bound on the cost of the window. -/
def Fits (u : Ultrafilter ι) (H : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in u, (∑ w ∈ B i, cost w) ≤ C * H i

variable (hh : Tendsto H u atTop) (hb : Fits B u H)

def mass (hh : Tendsto H u atTop) (hb : Fits B u H) : Mass u (fun i => ↥(B i)) where
  w z := cost z.2.val / max 1 (H z.1)
  nn z := (div_pos (cost_pos _) (lt_max_of_lt_left zero_lt_one)).le
  sum _ := summable_of_hasFiniteSupport (Set.toFinite _)
  budget := by
    obtain ⟨C,hC,h⟩ := hb
    refine ⟨C,hC,?_⟩
    filter_upwards [hh.eventually (eventually_ge_atTop 1),h] with i hi h'
    rw [tsum_fintype,← Finset.sum_div,max_eq_right hi,div_le_iff₀ (one_pos.trans_le hi)]
    exact (Finset.sum_coe_sort (B i) cost).trans_le h'

include hh hb in
/-- A bounded function on I_B may be chosen arbitrarily. The mass is
on the Stone space itself, indexed using only places in B. -/
theorem place_mass (f : Index B → ℝ) {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    ∃ g : C(Ultrafilter (Index B),ℝ), (∀ z, g (pure z) = f z) ∧
      Tendsto (fun i => (∑ w : ↥(B i), cost w.val * f ⟨i,w⟩) / H i) u
        (𝓝 (∫ v, g v ∂(mass B hh hb).stone)) := by
  obtain ⟨g,hg⟩ := bounded_extension hf
  refine ⟨g,hg,((mass B hh hb).stone_limit g).congr' ?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
  simp only [Mass.mean,mass,hg,max_eq_right hi,tsum_fintype,div_mul_eq_mul_div,Finset.sum_div]

open scoped Classical
open Adelic

def inclusion (z : Index B) : Adelic.Site F := ⟨z.1,place B z⟩

omit [∀ i, NumberField (F i)] in
lemma inclusion_injective : Function.Injective (inclusion B) := by
  rintro ⟨i,x⟩ ⟨k,y⟩ h
  obtain ⟨rfl,e⟩ := Sigma.mk.inj h
  exact congrArg (Sigma.mk i) (Subtype.ext (Place.fin.inj (eq_of_heq e)))

omit [∀ i, NumberField (F i)] in
lemma member (i : ι) (w : Place (F i)) :
    (⟨i,w⟩ : Adelic.Site F) ∈ range (inclusion B) ↔ w ∈ (B i).image Place.fin := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k,y⟩,h⟩
    obtain ⟨rfl,e⟩ := Sigma.mk.inj h
    exact ⟨y.val,y.property,eq_of_heq e⟩
  · rintro ⟨y,h,rfl⟩
    exact ⟨⟨i,⟨y,h⟩⟩,rfl⟩

/-- The same window padded by zeros on the adelic index set. -/
def gap (z : Adelic.Site F) : ℝ :=
  (range (inclusion B)).indicator (fun z => ArithmeticJacobian.step z.2) z

lemma gap_nonneg (z : Adelic.Site F) : 0 ≤ gap B z :=
  Set.indicator_nonneg (fun _ _ => ArithmeticJacobian.step_nonneg _) _

lemma gap_cost (i : ι) :
    ∑' w, Adelic.weight ⟨i,w⟩ * gap B ⟨i,w⟩ = ∑ w ∈ B i, cost w := by
  rw [tsum_eq_sum (s := (B i).image Place.fin),Finset.sum_image
    (show Function.Injective (Place.fin (K := F i)) from fun _ _ => Place.fin.inj).injOn]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [gap,indicator_of_mem (show (⟨i,Place.fin w⟩ : Adelic.Site F) ∈ range (inclusion B) from
      ⟨⟨i,⟨w,hw⟩⟩,rfl⟩)]
    exact ArithmeticJacobian.weight_mul_step w
  · intro w hw
    rw [gap,indicator_of_notMem (mt (member B i w).mp hw),mul_zero]

lemma gap_summable (i : ι) :
    Summable (fun w => Adelic.weight ⟨i,w⟩ * gap B ⟨i,w⟩) := by
  apply summable_of_hasFiniteSupport
  refine ((B i).image Place.fin).finite_toSet.subset fun w hw => ?_
  by_contra h
  exact hw (by simp only [gap,indicator_of_notMem (mt (member B i w).mp h),mul_zero])

def padded (hb : Fits B u H) : Window u H (Adelic.weight (F := F)) where
  d := gap B
  nn := gap_nonneg B
  sum := gap_summable B
  bd := by
    obtain ⟨C,hC,h⟩ := hb
    refine ⟨C,hC.le,?_⟩
    filter_upwards [h] with i hi
    simp only [abs_of_nonneg (gap_nonneg _ _)]
    exact ⟨gap_summable B i,(gap_cost B i).trans_le hi⟩

include hh hb in
/-- Equality of the measure of the narrow product and that of the
zero extension, after the clopen embedding. -/
theorem padded_eq :
    (mass B hh hb).stone.map (Ultrafilter.map (inclusion B)) =
      ((padded B hb).mass hh (fun z => z.2.weight_pos)).stone := by
  let N := (padded B hb).mass hh (fun z => z.2.weight_pos)
  have h : N.w = (range (inclusion B)).indicator N.w := by
    funext z
    by_cases hz : z ∈ range (inclusion B)
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      change Adelic.weight z * gap B z / _ = _
      rw [gap,indicator_of_notMem hz,mul_zero,zero_div]
  have hr := N.restrict N _ h
  refine Eq.trans ((mass B hh hb).stone_restrict N (fun i x => x.val.place)
    (fun i _ _ h => Subtype.ext (Place.fin.inj h)) ?_) ?_
  · intro i w
    have hw : (⟨i,w.val.place⟩ : Adelic.Site F) ∈ range (inclusion B) := ⟨⟨i,w⟩,rfl⟩
    change cost w.val / _ = w.val.place.weight * gap B ⟨i,w.val.place⟩ / _
    rw [gap,indicator_of_mem hw,cost,ArithmeticJacobian.weight_mul_step]
  · change N.stone.restrict {v | range (inclusion B) ∈ v} = N.stone
    rw [Mass.stone,Measure.restrict_map continuous_subtype_val.measurable
      (ultrafilter_isClosed_basic _).measurableSet]
    exact congrArg (Measure.map Subtype.val) hr.symm

include hh hb in
/-- The window measure, pushed forward from βI_B into the common
Stone space, is the measure in the density formula on the fibre. -/
theorem density (D : Layer u H (Adelic.weight (F := F)))
    (h : Controlled u D.s (gap B)) :
    ∃ g : C(Fibre u F,ℝ), Limits (fun z => gap B z / D.s z) g ∧ (∀ v, 0 ≤ g v) ∧
      (mass B hh hb).stone.map (Ultrafilter.map (inclusion B)) =
        (D.μ.withDensity (fun v => ENNReal.ofReal (g v))).map Subtype.val := by
  obtain ⟨g,hg,hn,he⟩ := (padded B hb).withDensity hh (fun z => z.2.weight_pos) D h
  refine ⟨g,hg,hn,(padded_eq B hh hb).trans ?_⟩
  exact congrArg (Measure.map Subtype.val) he

include hh hb in
theorem inclusion_eq {C : ∀ i, Finset (FinPlace (F i))} (hC : Fits C u H)
    (h : ∀ i, B i ⊆ C i) :
    let j : Index B → Index C := fun z => ⟨z.1,⟨z.2.val,h _ z.2.property⟩⟩
    (mass B hh hb).stone.map (Ultrafilter.map j) =
      (mass C hh hC).stone.restrict {v | range j ∈ v} :=
  (mass B hh hb).stone_restrict (mass C hh hC)
    (fun i x => ⟨x.val,h i x.property⟩)
    (fun i _ _ e => Subtype.ext (congrArg (fun y : ↥(C i) => y.val) e)) (fun _ _ => rfl)

end PrimeWindow
end VojtaGVF.Distribution
