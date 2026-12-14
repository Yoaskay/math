module

public import VojtaGVF.Distribution
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.TietzeExtension

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

namespace VojtaGVF.Distribution

section Window
open scoped ENNReal
variable {ι : Type} {α : ι → Type} {u : Ultrafilter ι}
local notation "Site" => Σ i, α i
local notation "Y" => Spot u α

/-- The part of the clopen closure of T lying above u. -/
def patch (u : Ultrafilter ι) (T : Set (Site)) : Set (Spot u α) := {v | T ∈ v.val}

lemma clopen (u : Ultrafilter ι) (T : Set (Site)) : IsClopen (patch u T) :=
  ⟨(ultrafilter_isClosed_basic T).preimage continuous_subtype_val,
    (ultrafilter_isOpen_basic T).preimage continuous_subtype_val⟩

lemma patch_union (u : Ultrafilter ι) (S T : Set (Site)) :
    patch u (S ∪ T) = patch u S ∪ patch u T :=
  Set.ext fun _ => Ultrafilter.union_mem_iff

lemma patch_inter (u : Ultrafilter ι) (S T : Set (Site)) :
    patch u (S ∩ T) = patch u S ∩ patch u T :=
  Set.ext fun _ => Filter.inter_mem_iff

lemma patch_compl (u : Ultrafilter ι) (T : Set (Site)) :
    patch u Tᶜ = (patch u T)ᶜ :=
  Set.ext fun _ => Ultrafilter.compl_mem_iff_notMem

lemma Limits.indicator {f : (Site) → ℝ} {g : Y → ℝ} (h : Limits f g) (T : Set (Site)) :
    Limits (T.indicator f) ((patch u T).indicator g) := by
  classical
  intro v
  by_cases ht : T ∈ v.val
  · rw [Set.indicator_of_mem (show v ∈ patch u T from ht)]
    refine (h v).congr' ?_
    exact (show ∀ᶠ z in v.val, z ∈ T from ht).mono fun _ hz => (Set.indicator_of_mem hz _).symm
  · rw [Set.indicator_of_notMem (show v ∉ patch u T from ht)]
    refine tendsto_const_nhds.congr' ?_
    exact (show ∀ᶠ z in v.val, z ∉ T from Ultrafilter.compl_mem_iff_notMem.mpr ht).mono
      fun _ hz => (Set.indicator_of_notMem hz _).symm

variable [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]

namespace Mass

variable (M : Mass u α)

def μ : Measure Y := M.measure.choose

instance : M.μ.Regular := M.measure.choose_spec.1
instance : IsFiniteMeasure M.μ := M.measure.choose_spec.2.1

theorem limit {f : (Site) → ℝ} {g : C(Y,ℝ)} (h : Limits f g) :
    Tendsto (M.mean f) u (𝓝 (∫ v, g v ∂M.μ)) :=
  M.measure.choose_spec.2.2 g f h

theorem patch_limit (T : Set (Site)) :
    Tendsto (M.mean (T.indicator 1)) u (𝓝 (M.μ.real (patch u T))) := by
  rw [← integral_indicator_one (μ := M.μ) (clopen u T).isClosed.measurableSet]
  exact M.limit (g := ⟨_,(clopen u T).continuous_indicator continuous_const⟩)
    (Limits.indicator (g := 1) (fun _ => tendsto_const_nhds) T)

/-- Restriction to another window is literal restriction of measures. -/
theorem restrict (N : Mass u α) (T : Set (Site))
    (h : N.w = T.indicator M.w) :
    N.μ = M.μ.restrict (patch u T) := by
  have : (M.μ.restrict (patch u T)).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (closed u α) g.toContinuousMap
  let f (z : Site) := G (pure z)
  have hf : Limits f g.toContinuousMap := by
    intro v
    rw [← hG]
    exact (G.continuous.tendsto v.val).comp v.val.tendsto_pure_self
  rw [← integral_indicator (μ := M.μ) (clopen u T).isClosed.measurableSet]
  refine tendsto_nhds_unique (N.limit hf) ((M.limit
    (g := ⟨_,(clopen u T).continuous_indicator g.continuous⟩) (hf.indicator T)).congr fun i => ?_)
  unfold mean
  rw [h]
  exact tsum_congr fun x => by
    rw [← indicator_mul_right, ← indicator_mul_left]

end Mass

/-- Domination transfers regularity here even though the Stone space
need not be second countable. -/
private theorem regular_of_le {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    [μ.Regular] [IsFiniteMeasure μ] (h : ν ≤ μ) : ν.Regular := by
  have := isFiniteMeasure_of_le μ h
  have : ν.OuterRegular := by
    constructor
    intro A ha r hr
    obtain ⟨U,hAU,hU,_,hu⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top μ A)
      (tsub_pos_of_lt hr).ne'
    refine ⟨U,hAU,hU,?_⟩
    have hl := lt_tsub_iff_right.mp ((h (U \ A)).trans_lt hu)
    have he := measure_sdiff_add_inter (μ := ν) U ha
    rw [inter_eq_self_of_subset_right hAU] at he
    exact he.symm.trans_lt hl
  constructor
  intro U hu r hr
  obtain ⟨K,hKU,hK,hk⟩ := hu.measurableSet.exists_isCompact_sdiff_lt (measure_ne_top μ U)
    (tsub_pos_of_lt hr).ne'
  refine ⟨K,hKU,hK,?_⟩
  by_contra! h'
  have hl := lt_tsub_iff_right.mp ((h (U \ K)).trans_lt hk)
  have he := measure_sdiff_add_inter (μ := ν) U hK.measurableSet
  rw [inter_eq_self_of_subset_right hKU] at he
  exact hl.not_ge (he.symm.trans_le (add_le_add le_rfl h'))

/-- A density identity on the Stone fibre follows from testing
against observables admitting continuous representatives. -/
theorem density_ext {μ ν : Measure Y} [μ.Regular] [ν.Regular] [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {g : C(Y,ℝ)} (h0 : ∀ v, 0 ≤ g v)
    (h : ∀ {f : (Site) → ℝ} {k : C(Y,ℝ)}, Limits f k →
      (∫ v, k v ∂ν) = ∫ v, g v * k v ∂μ) :
    ν = μ.withDensity (fun v => ENNReal.ofReal (g v)) := by
  have hr : (μ.withDensity (fun v => ENNReal.ofReal (g v))).Regular := by
    have hle : μ.withDensity (fun v => ENNReal.ofReal (g v)) ≤
        ENNReal.ofReal ‖g‖ • μ := by
      rw [← withDensity_const]
      exact withDensity_mono (.of_forall fun v => ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (g.norm_coe_le_norm v)))
    have := Measure.Regular.smul (μ := μ) (ENNReal.ofReal_ne_top (r := ‖g‖))
    exact regular_of_le hle
  refine Measure.ext_of_integral_eq_on_compactlySupported fun k => ?_
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (closed u α) k.toContinuousMap
  let f (z : Site) := G (pure z)
  have hf : Limits f k.toContinuousMap := by
    intro v
    rw [← hG]
    exact (G.continuous.tendsto v.val).comp v.val.tendsto_pure_self
  rw [integral_withDensity_eq_integral_toReal_smul g.continuous.measurable.ennreal_ofReal
    (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  exact h hf

omit [BorelSpace (Spot u α)] in
/-- Multiply a controlled test, which itself need not be bounded,
by an arbitrary observable with a continuous limit on the fibre. -/
theorem Layer.weighted_limit {H : ι → ℝ} {b : (Site) → ℝ}
    (D : Layer u H b) {d : (Site) → ℝ} (h : Controlled u D.s d)
    {g : C(Y,ℝ)} (hg : Limits (fun z => d z / D.s z) g) {f : (Site) → ℝ}
    {k : C(Y,ℝ)} (hf : Limits f k) :
    Tendsto (fun i => (∑' x, b ⟨i,x⟩ * (d ⟨i,x⟩ * f ⟨i,x⟩)) / H i) u
      (𝓝 (∫ v, g v * k v ∂D.μ)) := by
  have hi : Controlled u D.s (fun z => d z * f z) := by
    obtain ⟨C,hC,hc⟩ := h
    refine ⟨C*(‖k‖+1), mul_nonneg hC (by positivity), ?_⟩
    filter_upwards [hc,hf.bounded] with i hi hj x
    rw [abs_mul,mul_right_comm C]
    exact mul_le_mul (hi x) (hj x) (abs_nonneg _) (mul_nonneg hC (D.pos _).le)
  obtain ⟨j,_,hj,ht⟩ := D.integral _ hi
  have he : ⇑j = fun v => g v * k v := by
    funext v
    refine tendsto_nhds_unique (hj v) (((hg v).mul (hf v)).congr fun z => ?_)
    exact div_mul_eq_mul_div ..
  rwa [he] at ht

/-- A test d meeting the budget also gives its measure on every clopen
part of the spectrum. No interchange of an unbounded multiplicity with
a weak limit is required. -/
theorem Layer.density {H : ι → ℝ} {b : (Site) → ℝ} (D : Layer u H b)
    {d : (Site) → ℝ} (h : Controlled u D.s d) :
    ∃ g : C(Y,ℝ), Limits (fun z => d z / D.s z) g ∧
      ∀ T : Set (Site), Tendsto
        (fun i => (∑' x, b ⟨i,x⟩ * T.indicator d ⟨i,x⟩) / H i) u
        (𝓝 (∫ v in patch u T, g v ∂D.μ)) := by
  obtain ⟨g,_,hg,_⟩ := D.integral _ h
  refine ⟨g,hg,fun T => ?_⟩
  let k : C(Y,ℝ) := ⟨(patch u T).indicator 1, (clopen u T).continuous_indicator continuous_const⟩
  have hf : Limits (T.indicator 1) k :=
    Limits.indicator (g := 1) (fun _ => tendsto_const_nhds) T
  have ht := D.weighted_limit h hg hf
  have hs (z : Site) : d z * T.indicator 1 z = T.indicator d z := by
    by_cases hz : z ∈ T <;> simp [hz]
  have he : (fun v => g v * k v) = (patch u T).indicator g := by
    funext v
    by_cases hv : v ∈ patch u T <;> simp [k,hv]
  rw [he, integral_indicator (clopen u T).isClosed.measurableSet] at ht
  simpa only [hs] using ht

/-- The prime window construction takes d equal to the step on the
window and zero elsewhere. It also works for summable weighted windows. -/
structure Window (u : Ultrafilter ι) (H : ι → ℝ) {α : ι → Type}
    (b : (Σ i, α i) → ℝ) where
  d : (Σ i, α i) → ℝ
  nn : ∀ z, 0 ≤ d z
  sum : ∀ i, Summable (fun x => b ⟨i,x⟩ * d ⟨i,x⟩)
  bd : Budget u H b d

namespace Window

variable {H : ι → ℝ} {b : (Σ i, α i) → ℝ} (W : Window u H b)
  (hh : Tendsto H u atTop) (hb : ∀ z, 0 < b z)

def mass (hh : Tendsto H u atTop) (hb : ∀ z, 0 < b z) : Mass u α where
  w z := b z * W.d z / max 1 (H z.1)
  nn z := div_nonneg (mul_nonneg (hb z).le (W.nn _)) (zero_le_one.trans (le_max_left ..))
  sum i := (W.sum i).div_const (max 1 (H i))
  budget := by
    obtain ⟨C,hC,h⟩ := W.bd
    refine ⟨C+1,by positivity,?_⟩
    filter_upwards [hh.eventually (eventually_ge_atTop 1),h] with i hi ho
    have hl := ho.2
    simp only [abs_of_nonneg (W.nn _)] at hl
    rw [tsum_div_const,max_eq_right hi]
    exact ((div_le_iff₀ (one_pos.trans_le hi)).mpr hl).trans (lt_add_one _).le

include hh hb in
theorem measure_limit (T : Set (Site)) :
    Tendsto (fun i => (∑' x, b ⟨i,x⟩ * T.indicator W.d ⟨i,x⟩) / H i) u
      (𝓝 ((W.mass hh hb).μ.real (patch u T))) := by
  refine ((W.mass hh hb).patch_limit T).congr' ?_
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
  rw [Mass.mean,← tsum_div_const]
  refine tsum_congr fun x => ?_
  by_cases hx : (⟨i,x⟩ : Site) ∈ T <;> simp [hx,mass,max_eq_right hi]

include hh hb in
/-- Section 2, the window measure of each clopen set is given by
integrating a single continuous density against the adelic measure. -/
theorem density (D : Layer u H b) (h : Controlled u D.s W.d) :
    ∃ g : C(Y,ℝ), Limits (fun z => W.d z / D.s z) g ∧
      ∀ T : Set (Site), (W.mass hh hb).μ.real (patch u T) = ∫ v in patch u T, g v ∂D.μ := by
  obtain ⟨g,hg,ht⟩ := D.density h
  exact ⟨g,hg,fun T => tendsto_nhds_unique (W.measure_limit hh hb T) (ht T)⟩

include hh hb in
/-- Equality of Borel measures, so the window density can be used on
any measurable set, including ones that are not clopen. -/
theorem withDensity (D : Layer u H b) (h : Controlled u D.s W.d) :
    ∃ g : C(Y,ℝ), Limits (fun z => W.d z / D.s z) g ∧ (∀ v, 0 ≤ g v) ∧
      (W.mass hh hb).μ = D.μ.withDensity (fun v => ENNReal.ofReal (g v)) := by
  obtain ⟨g,_,hg,_⟩ := D.integral _ h
  have h0 : ∀ v, 0 ≤ g v := fun v => ge_of_tendsto (hg v)
    (.of_forall fun z => div_nonneg (W.nn _) (D.pos _).le)
  refine ⟨g,hg,h0,?_⟩
  have := D.finite
  have := D.regular
  apply density_ext h0
  intro f k hf
  refine tendsto_nhds_unique ((W.mass hh hb).limit hf)
    ((D.weighted_limit h hg hf).congr' ?_)
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
  rw [Mass.mean,← tsum_div_const]
  refine tsum_congr fun x => ?_
  simp only [mass,max_eq_right hi,div_mul_eq_mul_div,mul_assoc]

end Window

end Window

/-! A section of the system of places defines an isolated point on the
fibre.  The mass of the singleton is the limit of the corresponding
scaled place weights. -/
section GraphPoint
variable {ι : Type} {α : ι → Type} {u : Ultrafilter ι}
  {H : ι → ℝ} {b : (Σ i, α i) → ℝ}

def graph (w : ∀ i, α i) (i : ι) : Σ i, α i := ⟨i,w i⟩

def graphPoint (u : Ultrafilter ι) (w : ∀ i, α i) : Spot u α :=
  ⟨u.map (graph w), by rw [Ultrafilter.map_map]; exact Ultrafilter.map_id u⟩

lemma tendsto_graph (u : Ultrafilter ι) (w : ∀ i, α i) :
    Tendsto (graph w) u (graphPoint u w).val := tendsto_map

lemma graph_patch (u : Ultrafilter ι) (w : ∀ i, α i) :
    patch u (range (graph w)) = {graphPoint u w} := by
  ext v
  constructor
  · intro hv
    apply Subtype.ext
    change v.val = u.map (graph w)
    refine Eq.trans ?_ (congrArg (Ultrafilter.map (graph w)) v.property)
    rw [Ultrafilter.map_map]
    apply Ultrafilter.ext
    intro s
    change (∀ᶠ z in v.val, z ∈ s) ↔ (∀ᶠ (z : Σ i, α i) in v.val, graph w z.1 ∈ s)
    apply eventually_congr
    filter_upwards [show ∀ᶠ z in v.val, z ∈ range (graph w) from hv]
    rintro _ ⟨i,rfl⟩
    exact Iff.rfl
  · rintro rfl
    change ∀ᶠ i in u, graph w i ∈ range (graph w)
    exact .of_forall mem_range_self

variable [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]

theorem Layer.graph_mass (D : Layer u H b) (w : ∀ i, α i) :
    Tendsto (fun i => b (graph w i) * D.s (graph w i) / H i) u
      (𝓝 (D.μ.real {graphPoint u w})) := by
  have h : Controlled u D.s D.s := by
    refine ⟨1,zero_le_one,.of_forall fun i x => ?_⟩
    rw [one_mul,abs_of_pos (D.pos _)]
  obtain ⟨g,hg,ht⟩ := D.density h
  have he : ⇑g = fun _ => (1:ℝ) := by
    funext v
    exact tendsto_nhds_unique (hg v) (tendsto_const_nhds.congr fun z => (div_self (D.pos z).ne').symm)
  have hm := ht (range (graph w))
  rw [graph_patch,he,setIntegral_const,smul_eq_mul,mul_one] at hm
  refine hm.congr fun i => ?_
  rw [tsum_eq_single (w i),indicator_of_mem (show (⟨i,w i⟩ : Σ j, α j) ∈ range (graph w) from ⟨i,rfl⟩)]
  · rfl
  intro x hx
  have hnot : (⟨i,x⟩ : Σ i, α i) ∉ range (graph w) := by
    rintro ⟨j,hj⟩
    obtain ⟨rfl,h'⟩ := Sigma.mk.inj_iff.mp hj
    exact hx (eq_of_heq h').symm
  rw [indicator_of_notMem hnot,mul_zero]

end GraphPoint

end VojtaGVF.Distribution
