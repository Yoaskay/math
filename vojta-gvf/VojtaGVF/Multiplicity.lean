module
public import VojtaGVF.Realization
public import VojtaGVF.Window
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
open scoped ENNReal

namespace VojtaGVF.Distribution
variable {ι : Type} {α : ι → Type} {u : Ultrafilter ι}
local notation "Site" => Σ i, α i
local notation "Y" => Spot u α

/-- Real.log 0 and the real inverse of 0 are both 0 in Lean. On the
closed set {0} ∪ {exp (-j) | j : ℕ} this is precisely the function
g from §2, including its values at 0 and 1. -/
def discount (t : ℝ) := (-Real.log t)⁻¹

@[simp] theorem discount_zero : discount 0 = 0 := by simp [discount]
@[simp] theorem discount_one : discount 1 = 0 := by simp [discount]
@[simp] theorem discount_exp (j : ℕ) : discount (Real.exp (-(j:ℝ))) = (j : ℝ)⁻¹ := by
  simp [discount]

theorem exponential_limit (m : (Site) → ℕ) :
    ∃ r : C(Y,ℝ), Limits (fun z => Real.exp (-(m z : ℝ))) r ∧
      Continuous (fun v => discount (r v)) ∧
      Limits (fun z => (m z : ℝ)⁻¹) (fun v => discount (r v)) ∧
      ∀ v : Y, r v = 0 ↔ Tendsto m v.val atTop := by
  have hr' (z : Site) : |Real.exp (-(m z : ℝ))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  obtain ⟨r,hr⟩ := continuous_limit (u := u)
    (f := fun z => Real.exp (-(m z : ℝ))) (.of_forall fun _ _ => hr' _)
  have ht (v : Y) : Tendsto (fun z => (m z : ℝ)⁻¹) v.val (𝓝 (discount (r v))) ∧
      (r v = 0 ↔ Tendsto m v.val atTop) := by
    have h0 (h : Tendsto m v.val atTop) : r v = 0 :=
      tendsto_nhds_unique (hr v) (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.comp h))
    rcases (v.val.map m).le_cofinite_or_eq_pure with h|⟨j,h⟩
    · have hm : Tendsto m v.val atTop := h.trans_eq Nat.cofinite_eq_atTop
      rw [h0 hm,discount_zero]
      exact ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm),
        iff_of_true rfl hm⟩
    · have hj : ∀ᶠ z in v.val, m z = j := by
        show {j} ∈ v.val.map m
        rw [h]
        exact rfl
      have he : r v = Real.exp (-(j:ℝ)) := tendsto_nhds_unique (hr v)
        (tendsto_const_nhds.congr' (hj.mono fun _ hz => by simp only [hz]))
      refine ⟨?_,⟨fun hz => ((Real.exp_pos _).ne' (he.symm.trans hz)).elim,h0⟩⟩
      rw [he,discount_exp]
      exact tendsto_const_nhds.congr' (hj.mono fun _ hz => by simp only [hz])
  have hb (j : ℕ) : |(j:ℝ)⁻¹| ≤ 1 := by
    cases j with
    | zero => simp
    | succ n =>
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
  obtain ⟨g,hg⟩ := continuous_limit (u := u) (f := fun z => (m z : ℝ)⁻¹)
    (.of_forall fun _ _ => hb _)
  have he : (fun v => discount (r v)) = g := funext fun v =>
    tendsto_nhds_unique (ht v).1 (hg v)
  exact ⟨r,hr,he.symm ▸ g.continuous,fun v => (ht v).1,fun v => (ht v).2⟩

variable [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)]

/-- Recover the entire truncated measure from the measure counting
multiplicities. No upper bound on the multiplicity function is needed.
Mass with multiplicities escaping to infinity is discarded. -/
theorem Mass.recover (M N : Mass u α) (m : (Site) → ℕ)
    (hm : ∀ z, N.w z = M.w z * m z) :
    ∃ r : C(Y,ℝ), Limits (fun z => Real.exp (-(m z : ℝ))) r ∧
      (∀ v : Y, r v = 0 ↔ Tendsto m v.val atTop) ∧ Continuous (fun v => discount (r v)) ∧
      M.μ.restrict (patch u {z | 0 < m z}) =
        N.μ.withDensity (fun v => ENNReal.ofReal (discount (r v))) := by
  obtain ⟨r,hr,hc,hg,h0⟩ := exponential_limit (u := u) m
  let T := {z | 0 < m z}
  let g : C(Y,ℝ) := ⟨_,hc⟩
  have : (M.μ.restrict (patch u T)).Regular :=
    Measure.Regular.restrict_of_measure_ne_top (measure_ne_top _ _)
  refine ⟨r,hr,h0,hc,density_ext (g := g)
    (fun v => ge_of_tendsto (hg v) (.of_forall fun _ => by positivity)) ?_⟩
  intro f k hf
  rw [← integral_indicator (μ := M.μ) (clopen u T).isClosed.measurableSet]
  have hp := M.limit (g := ⟨_,(clopen u T).continuous_indicator k.continuous⟩) (hf.indicator T)
  have hn := N.limit (g := g * k) (f := fun z => (m z : ℝ)⁻¹ * f z)
    (fun v => (hg v).mul (hf v))
  refine tendsto_nhds_unique hp (hn.congr fun i => ?_)
  apply tsum_congr
  intro x
  let z : Site := ⟨i,x⟩
  change N.w z * ((m z : ℝ)⁻¹ * f z) = M.w z * T.indicator f z
  rw [hm,mul_assoc]
  by_cases h : 0 < m z
  · rw [Set.indicator_of_mem (show z ∈ T from h),mul_inv_cancel_left₀ (by positivity)]
  rw [Set.indicator_of_notMem (show z ∉ T from h),Nat.eq_zero_of_not_pos h]
  simp

open Set

/-- Points on the spectral fibre that see the multiplicity tend to infinity. -/
def escapeSet (u : Ultrafilter ι) (m : (Site) → ℕ) : Set (Spot u α) :=
  {v | Tendsto m v.val atTop}

omit [MeasurableSpace (Spot u α)] [BorelSpace (Spot u α)] in
theorem escape_inter (m : (Site) → ℕ) :
    escapeSet u m = ⋂ n : ℕ, patch u {z | n < m z} := by
  ext v
  rw [mem_iInter]
  constructor
  · exact fun h n => h.eventually (eventually_gt_atTop n)
  · exact fun h => tendsto_atTop.2 fun n =>
      (show ∀ᶠ z in v.val, n < m z from h n).mono (fun _ hz => hz.le)

/-- Exact criterion for loss of information on forgetting multiplicities.
The multiplicity-weighted measure can be recovered as a measure
absolutely continuous with respect to the original one precisely
when it gives no mass to escaping multiplicities. -/
theorem Mass.escape_criterion (M N : Mass u α) (m : (Site) → ℕ)
    (hm : ∀ z, N.w z = M.w z * m z) :
    M.μ (escapeSet u m) = 0 ∧ (N.μ ≪ M.μ ↔ N.μ (escapeSet u m) = 0) := by
  let S := patch u {z | 0 < m z}
  have hS : MeasurableSet S := (clopen ..).isClosed.measurableSet
  have hz : N.μ Sᶜ = 0 := by
    have h := N.patch_limit {z | 0 < m z}ᶜ
    rw [patch_compl] at h
    have he : N.μ.real Sᶜ = 0 := by
      refine tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => ?_)
      symm
      unfold mean
      refine Eq.trans (tsum_congr (g := fun _ => 0) (fun x => ?_)) (by simp)
      by_cases hx : 0 < m ⟨i,x⟩
      · simp [hx]
      simp [hm,Nat.eq_zero_of_not_pos hx]
    exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (measure_ne_top _ _)
  obtain ⟨r,hr,h0,hc,he⟩ := M.recover N m hm
  let f := fun v => ENNReal.ofReal (discount (r v))
  have hf : Measurable f := hc.measurable.ennreal_ofReal
  have null (s : Set Y) :
      M.μ (s ∩ S) = 0 ↔ N.μ ({v | f v ≠ 0} ∩ s) = 0 := by
    rw [← Measure.restrict_apply' hS,he]
    exact withDensity_apply_eq_zero hf
  have ha : M.μ (escapeSet u m) = 0 := by
    have hs : escapeSet u m ⊆ S := fun _ hv => hv.eventually (eventually_gt_atTop 0)
    rw [← inter_eq_self_of_subset_left hs,null]
    have h : {v | f v ≠ 0} ∩ escapeSet u m = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun v hv => hv.1 ?_
      simp [f,(h0 v).mpr hv.2]
    rw [h,measure_empty]
  refine ⟨ha,fun h => h ha,fun h s hs => ?_⟩
  have ht := (null s).mp (measure_mono_null inter_subset_left hs)
  refine measure_mono_null (t := Sᶜ ∪ escapeSet u m ∪ ({v | f v ≠ 0} ∩ s)) ?_
    (measure_union_null (measure_union_null hz h) ht)
  intro v hv
  by_cases hS' : v ∈ S
  · rcases (v.val.map m).le_cofinite_or_eq_pure with ht|⟨j,hj⟩
    · exact .inl (.inr (show Tendsto m v.val atTop from ht.trans_eq Nat.cofinite_eq_atTop))
    have hmj : ∀ᶠ z in v.val, m z = j := by
      show {j} ∈ v.val.map m
      rw [hj]
      exact rfl
    obtain ⟨z,hz',hj'⟩ := ((show ∀ᶠ z in v.val, 0 < m z from hS').and hmj).exists
    have hpos : 0 < j := hj' ▸ hz'
    have hr' : r v = Real.exp (-(j:ℝ)) := tendsto_nhds_unique (hr v)
      (tendsto_const_nhds.congr' (hmj.mono fun _ h => by simp only [h]))
    refine .inr ⟨?_,hv⟩
    change f v ≠ 0
    unfold f
    rw [hr',discount_exp]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by exact_mod_cast hpos))).ne'
  · exact .inl (.inl hS')

/-- The mass at infinite depth is exactly the iterated limit of the
multiplicity tails. The cutoff is taken to infinity *last*. -/
theorem Mass.tail_limit (N : Mass u α) (m : (Site) → ℕ) :
    Tendsto (fun n : ℕ => N.μ.real (patch u {z | n < m z})) atTop
      (𝓝 (N.μ.real (escapeSet u m))) := by
  let A (n : ℕ) := patch u {z | n < m z}
  have ha : Antitone A := by
    intro i j hij v h
    exact Filter.mem_of_superset (show {z | j < m z} ∈ (v.val : Filter _) from h)
      fun _ hz => hij.trans_lt hz
  have ht := tendsto_measure_iInter_atTop (μ := N.μ)
    (fun n => (clopen ..).isClosed.measurableSet.nullMeasurableSet)
    ha ⟨0,measure_ne_top _ _⟩
  rw [escape_inter]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

theorem Mass.ac_iff_tail (M N : Mass u α) (m : (Site) → ℕ)
    (hm : ∀ z, N.w z = M.w z * m z) :
    N.μ ≪ M.μ ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ᶠ i in u, N.mean ({z | n < m z}.indicator 1) i < ε := by
  rw [(M.escape_criterion N m hm).2]
  have ht := N.tail_limit m
  constructor
  · intro h ε hε
    rw [Measure.real_def,h,ENNReal.toReal_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    exact (N.patch_limit _).eventually (gt_mem_nhds hn)
  intro h
  have hz : N.μ.real (escapeSet u m) ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    refine le_of_tendsto ht ?_
    filter_upwards [h ε hε] with n hn
    exact le_of_tendsto (N.patch_limit _) (hn.mono fun _ hi => hi.le)
  exact ((ENNReal.toReal_eq_zero_iff _).mp (hz.antisymm ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)

end VojtaGVF.Distribution

namespace VojtaGVF.Adelic
open Distribution

variable {ι E J : Type} {F : ι → Type} [Field E]
  [∀ i, Field (F i)] [∀ i, NumberField (F i)] {u : Ultrafilter ι}
  {H : ι → ℝ} (hh : Tendsto H u atTop)

/-- Simultaneous version of the two descriptions in §2. One measure
on the same fibre realizes every tuple height, the signed tests and
the countably many prescribed window measures, including windows
weighted by multiplicity. -/
theorem jointWindows {K : Type} [Countable K] [Countable E] [Countable J] (e : E →+* Global.L F hh)
    (f : J → Site F → ℝ) (hf : ∀ j, Budget u H weight (f j))
    (W : K → Window u H (weight (F := F))) :
    ∃ A : System u H ((Ultrafield.bddHeight hh).subtype.comp e),
      (∀ (B : Type) [Fintype B] (x : B → E), x ≠ 0 →
        Global.h hh (e ∘ x) = ↑(∫ v, logMax (A.abs v) x ∂A.D.μ)) ∧
      (∀ a, (∫ v, Real.log (A.abs v a) ∂A.D.μ) = 0) ∧
      (∀ j, ∃ g : C(Fibre u F, ℝ), Integrable g A.D.μ ∧
        Limits (fun z => f j z / A.D.s z) g ∧
        Tendsto (fun i => (∑' w, w.weight * f j ⟨i,w⟩) / H i) u (𝓝 (∫ v, g v ∂A.D.μ))) ∧
      (∀ k, ∃ g : C(Fibre u F, ℝ), Limits (fun z => (W k).d z / A.D.s z) g ∧
        (∀ v, 0 ≤ g v) ∧ ((W k).mass hh (fun z => z.2.weight_pos)).μ =
          A.D.μ.withDensity (fun v => ENNReal.ofReal (g v))) := by
  let t : J ⊕ K → Site F → ℝ := Sum.elim f (fun k => (W k).d)
  obtain ⟨A,ha,hb,ht⟩ := jointSpace hh e t (by
    rintro (j|k)
    · exact hf j
    exact (W k).bd)
  refine ⟨A,ha,hb,fun j => ht (.inl j),fun k => ?_⟩
  obtain ⟨g,_,hg,_⟩ := ht (.inr k)
  exact (W k).withDensity hh (fun z => z.2.weight_pos) A.D
    (A.D.automatic (fun v => ⟨g v,hg v⟩))

end VojtaGVF.Adelic
