module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Places
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

namespace VojtaGVF.Distribution

section Distribution
variable {ι : Type} {α : ι → Type} {u : Ultrafilter ι}
local notation "Site" => Σ i, α i
local notation "Y" => Spot u α

/-- The whole fibre, including places which are not limits of graphs of
single choices indexed by the stages. -/
lemma closed (u : Ultrafilter ι) (α : ι → Type) :
    IsClosed {v : Ultrafilter (Σ i, α i) | v.map Sigma.fst = u} := by
  have hc : Continuous (Ultrafilter.map (Sigma.fst (β := α))) := by
    refine (continuous_ultrafilter_extend (pure ∘ Sigma.fst)).congr fun v => ?_
    exact ultrafilter_extend_eq_iff.mpr ((v.map Sigma.fst).tendsto_pure_self.comp tendsto_map)
  exact isClosed_eq hc continuous_const

scoped instance : CompactSpace (Spot u α) := isCompact_iff_compactSpace.mp (closed u α).isCompact

theorem uniform {p : (Site) → Prop} (h : ∀ v : Y, ∀ᶠ z in v.val, p z) :
    ∀ᶠ i in u, ∀ a, p ⟨i,a⟩ := by
  have he : ∀ᶠ z in Filter.comap Sigma.fst u, p z :=
    Filter.mem_iff_ultrafilter.mpr fun v hv =>
      h ⟨v, Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr hv)⟩
  exact (eventually_comap.mp he).mono fun _ hi x => hi _ rfl

def Limits (f : (Site) → ℝ) (g : Y → ℝ) := ∀ v : Y, Tendsto f v.val (𝓝 (g v))

theorem continuous_limit {f : (Site) → ℝ} {C : ℝ}
    (h : ∀ᶠ i in u, ∀ x, |f ⟨i,x⟩| ≤ C) :
    ∃ g : C(Y, ℝ), Limits f g := by
  let f' : (Site) → Icc (-|C|) |C| := fun z =>
    ⟨max (-|C|) (min |C| (f z)), le_max_left ..,
      max_le ((neg_nonpos.mpr (abs_nonneg _)).trans (abs_nonneg _)) (min_le_left ..)⟩
  refine ⟨⟨fun v => (Ultrafilter.extend f' v.val).val,
    continuous_subtype_val.comp ((continuous_ultrafilter_extend f').comp
      continuous_subtype_val)⟩, fun v => ?_⟩
  refine ((continuous_subtype_val.tendsto _).comp
    (show Tendsto f' v.val (𝓝 (Ultrafilter.extend f' v.val)) from
      ultrafilter_extend_eq_iff.mp rfl)).congr' ?_
  filter_upwards [v.tendsto_fst.eventually h] with z hz
  have ⟨hl,hr⟩ := abs_le.mp ((hz z.2).trans (le_abs_self C))
  change max _ (min _ (f z)) = f z
  rw [min_eq_right hr,max_eq_right hl]

lemma Limits.bounded {f : (Site) → ℝ} {g : C(Y, ℝ)} (h : Limits f g) :
    ∀ᶠ i in u, ∀ x, |f ⟨i,x⟩| ≤ ‖g‖ + 1 := by
  refine uniform fun v => (h v).abs.eventually (ge_mem_nhds ?_)
  exact lt_of_le_of_lt (g.norm_coe_le_norm v) (lt_add_one _)

/-- Summable masses with uniformly bounded total in the ultrafilter.
No finite support or positivity of the total is assumed. -/
structure Mass (u : Ultrafilter ι) (α : ι → Type) where
  w : (Σ i, α i) → ℝ
  nn : ∀ z, 0 ≤ w z
  sum : ∀ i, Summable (fun x => w ⟨i,x⟩)
  budget : ∃ C, 0 < C ∧ ∀ᶠ i in u, (∑' x, w ⟨i,x⟩) ≤ C

namespace Mass

variable (M : Mass u α)

def mean (f : (Site) → ℝ) (i : ι) := ∑' x, M.w ⟨i,x⟩ * f ⟨i,x⟩

private lemma control {i : ι} {f : (Site) → ℝ} {C : ℝ} (h : ∀ x, |f ⟨i,x⟩| ≤ C) :
    Summable (fun x => M.w ⟨i,x⟩ * f ⟨i,x⟩) ∧
    |M.mean f i| ≤ (∑' x, M.w ⟨i,x⟩) * C := by
  have hb (x : α i) : ‖M.w ⟨i,x⟩ * f ⟨i,x⟩‖ ≤ M.w ⟨i,x⟩ * C := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (M.nn _)]
    exact mul_le_mul_of_nonneg_left (h x) (M.nn _)
  have hs := Summable.of_norm_bounded ((M.sum i).mul_right C) hb
  refine ⟨hs,?_⟩
  rw [mean,← Real.norm_eq_abs,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hb ((M.sum i).mul_right C))

private lemma hasLimit {f : (Site) → ℝ} {g : C(Y,ℝ)} (h : Limits f g) :
    ∃ r, Tendsto (M.mean f) u (𝓝 r) := by
  obtain ⟨C,_,hC⟩ := M.budget
  let B := C * (‖g‖ + 1)
  have hm : Icc (-B) B ∈ u.map (M.mean f) := by
    change ∀ᶠ i in u, M.mean f i ∈ Icc (-B) B
    filter_upwards [h.bounded,hC] with i hi hci
    exact abs_le.mp ((M.control hi).2.trans
      (mul_le_mul_of_nonneg_right hci (by positivity)))
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨r,hr⟩

private lemma compare {f f' : (Site) → ℝ} {g g' : C(Y,ℝ)}
    (h : Limits f g) (h' : Limits f' g') (hle : g ≤ g')
    {r r' : ℝ} (hr : Tendsto (M.mean f) u (𝓝 r)) (hr' : Tendsto (M.mean f') u (𝓝 r')) :
    r ≤ r' := by
  obtain ⟨C,hpos,hC⟩ := M.budget
  refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hr
    (hr'.add_const ε) ?_
  have hpt : ∀ᶠ i in u, ∀ x, f ⟨i,x⟩ ≤ f' ⟨i,x⟩ + ε/C := by
    refine uniform (p := fun z => f z ≤ f' z + ε/C) fun v => ?_
    have he : g v < g' v + ε/C := (hle v).trans_lt (lt_add_of_pos_right _ (div_pos hε hpos))
    exact ((h v).eventually_lt ((h' v).add_const _) he).mono
      fun _ hx => hx.le
  filter_upwards [hpt,h.bounded,h'.bounded,hC] with i hi h₁ h₂ hc
  have hsum := M.sum i
  have ht := (M.control h₂).1
  refine ((M.control h₁).1.tsum_le_tsum (g := fun x => M.w ⟨i,x⟩ * f' ⟨i,x⟩ +
    M.w ⟨i,x⟩ * (ε / C)) (fun x => ?_) (ht.add (hsum.mul_right _))).trans ?_
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hi x) (M.nn _)
  rw [ht.tsum_add (hsum.mul_right _), tsum_mul_right]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc (div_pos hε hpos).le).trans_eq
    (mul_div_cancel₀ ε hpos.ne'))

private lemma chooseMean (g : C(Y,ℝ)) :
    ∃ r, ∀ f : (Site) → ℝ, Limits f g → Tendsto (M.mean f) u (𝓝 r) := by
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (closed u α) g
  let f₀ (z : Site) := G (pure z)
  have hg : Limits f₀ g := by
    intro v
    rw [← hG]
    exact (G.continuous.tendsto v.val).comp v.val.tendsto_pure_self
  obtain ⟨r,hr⟩ := M.hasLimit hg
  refine ⟨r,fun f hf => ?_⟩
  obtain ⟨r',hr'⟩ := M.hasLimit hf
  rwa [le_antisymm (M.compare hg hf le_rfl hr hr') (M.compare hf hg le_rfl hr' hr)]

open CompactlySupported

/-- Existence of the regular measure on the compact fibre, including
summable stages and the case of vanishing limiting mass. -/
theorem measure [MeasurableSpace Y] [BorelSpace Y] :
    ∃ μ : Measure Y, μ.Regular ∧ IsFiniteMeasure μ ∧
      ∀ (g : C(Y,ℝ)) (f : (Site) → ℝ), Limits f g →
        Tendsto (M.mean f) u (𝓝 (∫ v, g v ∂μ)) := by
  choose m hm using M.chooseMean
  have lift (g : C(Y,ℝ)) : ∃ f : (Site) → ℝ, Limits f g := by
    obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq (closed u α) g
    exact ⟨fun z => G (pure z),fun v => by
      rw [← hG]
      exact (G.continuous.tendsto v.val).comp v.val.tendsto_pure_self⟩
  choose a ha using lift
  have hadd (g h : C(Y,ℝ)) : m (g+h) = m g + m h := by
    have hl := hm (g+h) (fun z => a g z + a h z) (fun v => (ha g v).add (ha h v))
    refine tendsto_nhds_unique hl (((hm _ _ (ha g)).add (hm _ _ (ha h))).congr' ?_)
    filter_upwards [(ha g).bounded,(ha h).bounded] with i hg hh
    simp only [mean,mul_add,(M.control hg).1.tsum_add (M.control hh).1]
  have hmul (r : ℝ) (g : C(Y,ℝ)) : m (r • g) = r * m g := by
    have hl := hm (r • g) (fun z => r * a g z) (fun v => (ha g v).const_mul r)
    refine tendsto_nhds_unique hl (((hm _ _ (ha g)).const_mul r).congr fun i => ?_)
    simp only [mean, mul_left_comm _ r,tsum_mul_left]
  let Λ : C_c(Y,ℝ) →ₚ[ℝ] ℝ := {
    toFun := fun g => m g.toContinuousMap
    map_add' := fun _ _ => hadd _ _
    map_smul' := fun _ _ => hmul _ _
    monotone' := fun {g h} hle => M.compare (ha g.toContinuousMap) (ha h.toContinuousMap)
      (fun v => hle v) (hm _ _ (ha _)) (hm _ _ (ha _)) }
  let μ := RealRMK.rieszMeasure Λ
  refine ⟨μ,inferInstance,inferInstance,fun g f hf => ?_⟩
  have he : ∫ v, g v ∂μ = m g :=
    RealRMK.integral_rieszMeasure Λ ⟨g, .of_compactSpace _⟩
  rw [he]
  exact hm g f hf

end Mass

end Distribution

section Envelope
variable {ι J : Type} {α : ι → Type} {u : Ultrafilter ι} {H : ι → ℝ}
local notation "Site" => Σ i, α i
local notation "Y" => Spot u α

private lemma sprinkle (A : Type) [Countable A] :
    ∃ a : A → ℝ, (∀ i, 0 < a i) ∧ Summable a ∧ ∑' i, a i ≤ 1 := by
  let := Encodable.ofCountable A
  obtain ⟨a,ha,c,hc,hc'⟩ := posSumOfEncodable (one_pos : (0:ℝ) < 1) A
  exact ⟨a,ha,hc.summable,hc.tsum_eq.trans_le hc'⟩

/-- Mix countably many subprobabilities with positive coefficients and
add a strictly positive background. -/
private lemma mixture {A : Type} [Countable A] {a : J → ℝ}
    (ha : ∀ j, 0 < a j) (hs : Summable a) (ht : ∑' j, a j ≤ 1)
    (q : J → A → ℝ) (hq : ∀ j x, 0 ≤ q j x) (hsq : ∀ j, Summable (q j))
    (htq : ∀ j, ∑' x, q j x ≤ 1) :
    ∃ w : A → ℝ, (∀ x, 0 < w x) ∧ Summable w ∧ (∑' x, w x) ≤ 2 ∧
      ∀ j x, a j * q j x ≤ w x := by
  obtain ⟨b,hb,hb',hb''⟩ := sprinkle A
  let f j x := a j * q j x
  have hn (j x) : 0 ≤ f j x := mul_nonneg (ha j).le (hq j x)
  have hle (j) : ∑' x, f j x ≤ a j := by
    unfold f
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (ha j).le (htq j)
  have hsum : Summable (fun j => ∑' x, f j x) :=
    .of_nonneg_of_le (fun j => tsum_nonneg (hn j)) hle hs
  have hprod : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun p => hn p.1 p.2)).mpr
      ⟨fun j => (hsq j).mul_left (a j),hsum⟩
  have hr : Summable (fun x => ∑' j, f j x) := hprod.prod_symm.prod
  refine ⟨fun x => b x + ∑' j, f j x,
    fun x => add_pos_of_pos_of_nonneg (hb x) (tsum_nonneg fun _ => hn _ _),
    hb'.add hr, ?_, fun j x => ?_⟩
  · rw [hb'.tsum_add hr,hprod.tsum_comm]
    exact (add_le_add hb'' ((hsum.tsum_le_tsum hle hs).trans ht)).trans_eq one_add_one_eq_two
  · exact ((hprod.prod_symm.prod_factor x).le_tsum j (fun _ _ => hn _ _)).trans
      (le_add_of_nonneg_left (hb x).le)

/-- Stagewise summability and normalized weighted L¹ boundedness. -/
def Budget (u : Ultrafilter ι) (H : ι → ℝ) (b f : (Site) → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in u, Summable (fun x => b ⟨i,x⟩ * |f ⟨i,x⟩|) ∧
    ∑' x, b ⟨i,x⟩ * |f ⟨i,x⟩| ≤ C * H i

theorem envelope [Countable J] [∀ i, Countable (α i)] (hh : Tendsto H u atTop)
    {b : (Site) → ℝ} (hb : ∀ z, 0 < b z) (c : J → (Site) → ℝ)
    (hc : ∀ j, Budget u H b (c j)) :
    ∃ M : Mass u α, (∀ z, 0 < M.w z) ∧
      ∀ j, Controlled u (fun z => max 1 (H z.1) * M.w z / b z) (c j) := by
  classical
  let d (i : ι) (j : J) (x : α i) := b ⟨i,x⟩ * |c j ⟨i,x⟩|
  let t i j := 1 + ∑' x, d i j x
  let q (i : ι) (j : J) (x : α i) := if Summable (d i j) then d i j x / t i j else 0
  have hd i j x : 0 ≤ d i j x := mul_nonneg (hb _).le (abs_nonneg _)
  have htp i j : 0 < t i j := add_pos_of_pos_of_nonneg one_pos (tsum_nonneg (hd i j))
  have hq i j x : 0 ≤ q i j x := by
    unfold q
    split
    · exact div_nonneg (hd _ _ _) (htp _ _).le
    · exact le_rfl
  have hsq i j : Summable (q i j) := by
    unfold q
    by_cases h : Summable (d i j)
    · simpa only [ite_eq_left h] using h.div_const (t i j)
    · simp [h]
  have htq i j : ∑' x, q i j x ≤ 1 := by
    unfold q
    by_cases h : Summable (d i j)
    · simp only [ite_eq_left h,tsum_div_const]
      exact (div_le_one (htp _ _)).mpr (le_add_of_nonneg_left one_pos.le)
    · simp [h]
  obtain ⟨a,ha,hs,ht⟩ := sprinkle J
  choose w hw hsw htw hle using fun i => mixture ha hs ht (q i) (hq i) (hsq i) (htq i)
  refine ⟨⟨fun z => w z.1 z.2,fun z => (hw _ _).le,hsw,⟨2,by norm_num,.of_forall htw⟩⟩,
    fun _ => hw _ _, fun j => ?_⟩
  obtain ⟨C,hC,hc'⟩ := hc j
  refine ⟨(1+C) / a j,div_nonneg (by positivity) (ha _).le,?_⟩
  filter_upwards [hc',hh.eventually (eventually_ge_atTop 1)] with i hi hH x
  have h1 : a j * (d i j x / t i j) ≤ w i x := by
    have hf : Summable (d i j) := hi.1
    simpa only [q, ite_eq_left hf] using hle i j x
  rw [← mul_div_assoc,div_le_iff₀ (htp i j)] at h1
  have h2 : t i j ≤ (1+C) * H i := by rw [add_mul,one_mul]; exact add_le_add hH hi.2
  change |c j ⟨i,x⟩| ≤ (1+C)/a j * (max 1 (H i) * w i x / b ⟨i,x⟩)
  rw [max_eq_right hH]
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (hw _ _).le)
  unfold d at h3
  have := ha j
  have := hb ⟨i,x⟩
  field_simp
  linarith

/-- All costs dominated by the same strictly positive scale can be
integrated on the same compact space. The sum is the genuine infinite sum. -/
structure Layer (u : Ultrafilter ι) (H : ι → ℝ) {α : ι → Type}
    (b : (Σ i, α i) → ℝ) [MeasurableSpace (Spot u α)] where
  s : (Σ i, α i) → ℝ
  pos : ∀ z, 0 < s z
  μ : Measure (Spot u α)
  finite : IsFiniteMeasure μ
  regular : μ.Regular
  integral : ∀ d, Controlled u s d →
    ∃ g : C(Spot u α, ℝ), Integrable g μ ∧
      Limits (fun z => d z / s z) g ∧
      Tendsto (fun i => (∑' x, b ⟨i,x⟩ * d ⟨i,x⟩) / H i) u (𝓝 (∫ v, g v ∂μ))

theorem scaled_measure [Countable J] [∀ i, Countable (α i)] [MeasurableSpace Y] [BorelSpace Y]
    (hh : Tendsto H u atTop) {b : (Site) → ℝ} (hb : ∀ z, 0 < b z) (c : J → (Site) → ℝ)
    (hc : ∀ j, Budget u H b (c j)) :
    ∃ L : Layer u H b, ∀ j, Controlled u L.s (c j) := by
  obtain ⟨M,hm,ctrl⟩ := envelope hh hb c hc
  let s (z : Site) := max 1 (H z.1) * M.w z / b z
  have hs z : 0 < s z := div_pos (mul_pos (one_pos.trans_le (le_max_left ..)) (hm z)) (hb z)
  obtain ⟨μ,hreg,hfin,hint⟩ := M.measure
  refine ⟨⟨s,hs,μ,hfin,hreg,?_⟩,ctrl⟩
  rintro d ⟨C,_,hC⟩
  obtain ⟨g,hg⟩ := continuous_limit (u := u) (f := fun z => d z / s z) (C := C) (by
    filter_upwards [hC] with i hi x
    rw [abs_div,abs_of_pos (hs _),div_le_iff₀ (hs _)]
    exact hi x)
  refine ⟨g,g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _),hg,
    (hint g _ hg).congr' ?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
  rw [Mass.mean,← tsum_div_const]
  refine tsum_congr fun x => ?_
  simp only [s,max_eq_right hi]
  have hb' := hb ⟨i,x⟩
  have hm' := hm ⟨i,x⟩
  have hh' : 0 < H i := one_pos.trans_le hi
  field_simp

end Envelope

end VojtaGVF.Distribution
