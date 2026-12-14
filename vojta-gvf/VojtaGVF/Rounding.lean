module

public import VojtaGVF.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
§12.1. From the sum of orders on the fibre to a fixed finite set of types.
Only the finite prime set and its partition vary with the sample.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Marked.Rounding
open Sequences Adelic Distribution
variable {I : Type} [Fintype I] {E : ℕ}

/-- The exponent attached to a prime with order vector v. -/
def unit (E : ℕ) (v : I → ℕ) := max 1 (Finset.univ.sup v / E)

lemma unit_pos (E : ℕ) (v : I → ℕ) : 0 < unit E v :=
  one_pos.trans_le (le_max_left ..)

lemma digit_lt (hE : 0 < E) (v : I → ℕ) (i : I) :
    v i / unit E v < 2 * E + 1 := by
  apply (Nat.div_lt_iff_lt_mul (unit_pos E v)).mpr
  have h1 : Finset.univ.sup v / E + 1 ≤ 2 * unit E v := by
    unfold unit
    omega
  refine lt_of_le_of_lt (Finset.le_sup (f := v) (Finset.mem_univ i))
    ((Nat.lt_mul_div_succ _ hE).trans_le ?_)
  exact (Nat.mul_le_mul_left E h1).trans (by nlinarith)

variable {v : I → ℕ}

lemma unit_bound (E : ℕ) (h : ∃ i, 0 < v i) :
    unit E v ≤ Finset.univ.sup v := by
  obtain ⟨i,hi⟩ := h
  exact max_le (hi.trans_le (Finset.le_sup (f := v) (Finset.mem_univ i))) (Nat.div_le_self ..)

lemma sup_le (v : I → ℕ) : Finset.univ.sup v ≤ ∑ i, v i :=
  Finset.sup_le fun _ hi => Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) hi

lemma digit_pos (E : ℕ) (h : ∃ i, 0 < v i) : ∃ i, 0 < v i / unit E v := by
  have : Nonempty I := ⟨h.choose⟩
  obtain ⟨i,_,e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty v
  exact ⟨i,Nat.div_pos ((unit_bound E h).trans_eq e) (unit_pos ..)⟩

/-- Exact loss estimate at one prime. In particular the subtracted
one is shared by the entire order vector. -/
theorem loss (hE : 0 < E) (v : I → ℕ) :
    (∑ i, (v i : ℝ)) - 1 - ((Fintype.card I : ℝ) + 1) / E * (∑ i, (v i : ℝ)) ≤
      ((∑ i, ((v i / unit E v : ℕ) : ℝ)) - 1) * (unit E v : ℝ) := by
  by_cases h : unit E v = 1
  · simp only [h,Nat.div_one,Nat.cast_one,mul_one]
    exact sub_le_self _ (by positivity)
  have e : unit E v = Finset.univ.sup v / E := max_eq_right (by unfold unit at h; omega)
  have h1 : (unit E v : ℝ) * E ≤ ∑ i, (v i : ℝ) := by
    exact_mod_cast (show unit E v * E ≤ ∑ i, v i by
      rw [e]
      exact (Nat.div_mul_le_self ..).trans (sup_le v))
  have h2 : ((Fintype.card I : ℝ) + 1) * (unit E v : ℝ) ≤
      ((Fintype.card I : ℝ) + 1) / E * (∑ i, (v i : ℝ)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr hE),mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hn : (∑ i, (v i : ℝ)) ≤ ∑ i, (((v i / unit E v : ℕ) : ℝ) + 1) * unit E v :=
    Finset.sum_le_sum fun i _ => by
      rw [mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (v i) (unit_pos E v)).le
  rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at hn
  linarith only [h2,hn]

/-- The type is fixed before choosing the marks or the point. -/
abbrev Key (J : I → Type) (E : ℕ) := (∀ i, Option (J i)) × (I → Fin (2 * E + 1))

variable {J : I → Type} [∀ i, Fintype (J i)]
  {m : Marks ℚ J} {x : I → ℚ} (hE : 0 < E)

def key (hE : 0 < E) (m : Marks ℚ J) (x : I → ℚ) (p : Nat.Primes) : Key J E :=
  (fun i => (chosen m x p i).choose,
    fun i => ⟨_,digit_lt hE (order m x p) i⟩)

def degree (k : Key J E) : ℕ := ∑ i, (k.2 i).val

def group (hE : 0 < E) (hr : Regular m x) (k : Key J E) : ℕ :=
  ∏ p ∈ (primes_finite hr).toFinset with key hE m x p = k, p.val ^ unit E (order m x p)

variable (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (k : Key J E)

lemma pos : 0 < group hE hr k :=
  Finset.prod_pos fun p _ => pow_pos p.property.pos _

lemma coprime : Pairwise (fun k l => Nat.Coprime (group hE hr k) (group hE hr l)) := by
  intro k l h
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_right
  apply (Nat.coprime_primes p.property q.property).mpr
  exact fun e => h (((Finset.mem_filter.mp hp).2).symm.trans
    ((congrArg (key hE m x) (Subtype.ext e)).trans (Finset.mem_filter.mp hq).2))

include hx in
lemma positive_degree [Nonempty I] (h : group hE hr k ≠ 1) : 1 ≤ degree k := by
  unfold group at h
  contrapose! h
  apply Finset.prod_eq_one
  intro p hp
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
  have ht : hits (vp p) m x := (primes_finite hr).mem_toFinset.mp hp
  obtain ⟨i,hi⟩ := digit_pos E ((hits_order p hr hx).mp ht)
  subst k
  exact False.elim (h.not_ge (hi.trans_le (Finset.single_le_sum
    (f := fun j => ((key hE m x p).2 j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))))

/-- Divisibility in ℤ for the actual primitive forms. -/
theorem divides (i : I) :
    (group hE hr k : ℤ) ^ (k.2 i).val ∣ integerValue (m i (k.1 i)) (x i) := by
  rw [← Nat.cast_pow,group,← Finset.prod_pow, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun p _ q _ hpq => ?_) fun p hp => ?_
  · exact Nat.Coprime.isCoprime (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _
      (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ((Nat.coprime_primes
        p.property q.property).mpr fun h => hpq (Subtype.ext h))))))
  obtain ⟨_,e⟩ := Finset.mem_filter.mp hp
  subst k
  rw [Int.natCast_dvd, ← pow_mul,
    p.property.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (integerValue_ne (hr _ _)))]
  exact (Nat.mul_div_le _ _).trans_eq (chosen m x p i).choose_spec

/-- Sum by fibres of the type map, including empty products. -/
lemma reindex (f : Key J E → ℝ) :
    (∑ k, f k * Real.log (group hE hr k)) = ∑ p ∈ (primes_finite hr).toFinset,
      f (key hE m x p) * (unit E (order m x p) : ℝ) * Real.log p.val := by
  rw [← Finset.sum_fiberwise _ (key hE m x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [group,Nat.cast_prod,Real.log_prod (fun p _ =>
    Nat.cast_ne_zero.mpr (pow_ne_zero _ p.property.ne_zero)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.cast_pow,Real.log_pow,(Finset.mem_filter.mp hp).2,mul_assoc]

variable [Nonempty I]

include hx in
theorem budget : (∑ k, Real.log (group hE hr k)) ≤ sumDepth m x := by
  have e := reindex hE hr (fun _ => 1)
  simp only [one_mul] at e
  rw [e,sumDepth_eq hr hx]
  apply Finset.sum_le_sum
  intro p hp
  have h : hits (vp p) m x := (primes_finite hr).mem_toFinset.mp hp
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast p.property.one_le))
  exact_mod_cast (unit_bound E ((hits_order p hr hx).mp h)).trans (sup_le _)

include hx in
/-- Equation (round) for the grouped integers defined above. -/
theorem bound :
    sumDepth m x - radical m x - ((Fintype.card I : ℝ) + 1) / E * sumDepth m x ≤
      ∑ k : Key J E, ((degree k : ℝ) - 1) * Real.log (group hE hr k) := by
  rw [reindex hE hr (fun k => (degree k : ℝ) - 1),sumDepth_eq hr hx,radical_eq hr,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have hl := mul_le_mul_of_nonneg_right (loss hE (order m x p))
    (Real.log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast p.property.one_le))
  rw [sub_mul,sub_mul,one_mul,mul_assoc (((Fintype.card I : ℝ) + 1) / E)] at hl
  simp only [degree,key,Nat.cast_sum]
  exact hl

variable {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {P : ι → Marks ℚ J} {X : ι → I → ℚ}

/-- The grouped factors and the scaled entries both use this
compactness argument for nonnegative real weights. -/
theorem compact_budget {B : Type} [Fintype B] (hh : Tendsto H u atTop)
    {c : ι → B → ℝ} {b : ι → ℝ} {s : ℝ} (hs : Tendsto (fun n => b n / H n) u (𝓝 s))
    (h : ∀ᶠ n in u, (∀ j, 0 ≤ c n j) ∧ (∑ j, c n j) ≤ b n) :
    ∃ w : B → ℝ, (∀ j, 0 ≤ w j ∧ Tendsto (fun n => c n j / H n) u (𝓝 (w j))) ∧ ∑ j, w j ≤ s := by
  have hH := hh.eventually (eventually_gt_atTop 0)
  have hw (j : B) : ∃ z, 0 ≤ z ∧ Tendsto (fun n => c n j / H n) u (𝓝 z) := by
    have hb : Set.Icc 0 (s+1) ∈ u.map (fun n => c n j / H n) := by
      change ∀ᶠ n in u, c n j / H n ∈ Set.Icc _ _
      filter_upwards [h,hH,hs.eventually (gt_mem_nhds (show s < s+1 by linarith))] with n hn h0 he
      exact ⟨div_nonneg (hn.1 j) h0.le,(div_le_div_of_nonneg_right
        ((Finset.single_le_sum (f := c n) (fun j _ => hn.1 j) (Finset.mem_univ j)).trans hn.2)
        h0.le).trans he.le⟩
    obtain ⟨z,hz,hz'⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
    exact ⟨z,hz.1,hz'⟩
  choose w hw using hw
  refine ⟨w,hw,le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun j _ => (hw j).2) hs ?_⟩
  filter_upwards [h,hH] with n hn h0
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hn.2 h0.le

/-- For a fixed E all grouped integers have simultaneous real weights.
The divisibilities are ordinary integer assertions at each good stage. -/
theorem weights (hE : 0 < E) (hh : Tendsto H u atTop)
    (hr : ∀ᶠ n in u, Regular (P n) (X n)) (hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0)
    {s d : ℝ} (hs : Tendsto (fun n => sumDepth (P n) (X n) / H n) u (𝓝 s))
    (hd : Tendsto (fun n => (sumDepth (P n) (X n) - radical (P n) (X n)) / H n) u (𝓝 d)) :
    ∃ (g : ι → Key J E → ℕ) (w : Key J E → ℝ),
      (∀ᶠ n in u, (∀ k, 0 < g n k) ∧ Pairwise (fun k l => Nat.Coprime (g n k) (g n l)) ∧
        ∀ k i, (g n k : ℤ) ^ (k.2 i).val ∣ integerValue (P n i (k.1 i)) (X n i)) ∧
      (∀ k, 0 ≤ w k ∧ Tendsto (fun n => Real.log (g n k) / H n) u (𝓝 (w k))) ∧
      (∑ k, w k) ≤ s ∧
      d - ((Fintype.card I : ℝ) + 1) / E * s ≤
        ∑ k, ((degree k : ℝ) - 1) * w k := by
  let g (n : ι) (k : Key J E) := if h : Regular (P n) (X n) then group hE h k else 1
  have hg {n} (h : Regular (P n) (X n)) (k) : g n k = group hE h k := dite_eq_left h
  have hH := hh.eventually (eventually_gt_atTop 0)
  have hcost : ∀ᶠ n in u, (∀ k, 0 ≤ Real.log (g n k)) ∧
      (∑ k, Real.log (g n k)) ≤ sumDepth (P n) (X n) := by
    filter_upwards [hr,hn] with n h h'
    simp_rw [hg h]
    exact ⟨fun k => Real.log_nonneg (by exact_mod_cast (pos hE h k)),budget hE h h'⟩
  obtain ⟨w,hw,hb⟩ := compact_budget hh hs hcost
  refine ⟨g,w,?_,hw,hb,?_⟩
  · filter_upwards [hr] with n h
    simp_rw [hg h]
    exact ⟨pos hE h,coprime hE h,divides hE h⟩
  apply le_of_tendsto_of_tendsto (hd.sub (hs.const_mul _))
    (tendsto_finsetSum _ fun k _ => (hw k).2.const_mul ((degree k : ℝ) - 1))
  filter_upwards [hr,hn,hH] with n h h' h0
  simp only [hg h,← mul_div_assoc,← Finset.sum_div,← sub_div]
  exact div_le_div_of_nonneg_right (bound hE h h') h0.le

/-- A strict excess on the common fibre survives any sufficiently fine
rounding. No independence or joint-radical inequality is assumed. -/
theorem transfer {K : Type} [Field K] [Countable K] {φ : K →+* Q u}
    (A : System u H φ) {q : Marks K J} {y : I → K}
    (hr : Regular q y) (hp : Represents φ q P) (hx : ∀ i, values u X i = φ (y i))
    (hne : ∀ i, values u X i ≠ 0) {L : ℝ}
    (hL : L < ∫ v, (∑ i, density A q y i v) - once A q y v ∂A.D.μ) :
    ∀ᶠ E : ℕ in atTop, ∃ (g : ι → Key J E → ℕ) (w : Key J E → ℝ),
      (∀ᶠ n in u, (∀ k, 0 < g n k) ∧ Pairwise (fun k l => Nat.Coprime (g n k) (g n l)) ∧
        ∀ k i, (g n k : ℤ) ^ (k.2 i).val ∣ integerValue (P n i (k.1 i)) (X n i)) ∧
      (∀ k, 0 ≤ w k ∧ Tendsto (fun n => Real.log (g n k) / H n) u (𝓝 (w k))) ∧
      (∑ k, w k) ≤ ∑ i, (∫ v, density A q y i v ∂A.D.μ) ∧
      L < ∑ k, ((degree k : ℝ) - 1) * w k := by
  let s := ∑ i, (∫ v, density A q y i v ∂A.D.μ)
  let d := ∫ v, (∑ i, density A q y i v) - once A q y v ∂A.D.μ
  have hs : Tendsto (fun n => sumDepth (P n) (X n) / H n) u (𝓝 s) := by
    simp only [sumDepth,Finset.sum_div]
    exact tendsto_finsetSum _ fun i _ => (row_integral A hr hp hx hne i).2.2
  have hd := (excess_integral A hr hp hx hne).2
  have ht : Tendsto (fun E : ℕ => d - ((Fintype.card I : ℝ) + 1) / E * s) atTop (𝓝 d) := by
    simpa only [zero_mul,sub_zero] using
      (((tendsto_const_nhds (x := (Fintype.card I : ℝ) + 1)).div_atTop
        tendsto_natCast_atTop_atTop).mul_const s).const_sub d
  have hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp (hne i)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (lt_mem_nhds hL)] with E hE he
  obtain ⟨g,w,hg,hw,hb,hv⟩ := weights hE A.growth (regular_stages hr hp hx) hn hs hd
  exact ⟨g,w,hg,hw,hb,he.trans_le hv⟩

end VojtaGVF.Marked.Rounding
