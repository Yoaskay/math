module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
public import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
§16 のアデール比較のうち、固定した一テンソルと有限素点集合についての部分。
OAI の整係数版で共通分母の素因子も調べ、積公式で分母の寄与を打ち消す。
全テンソルに同時に使える分布の構成は不要。
-/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
namespace VojtaGVF.TensorGeometry

variable {X K : Type} [Field K] [NumberField K] [Finite X]
  {H : ColdPrice K} {t : ℝ} {v : FinPlace K}

/-- 有限素点で各係数が `exp d` 以下なら、局所値の増加は高々 `t*d`。
係数ゼロおよび負の `d` も許す。 -/
theorem sample_le (P : H.Sample (.id K) t v) (ht : 0 < t)
    (L : Layout Plane X) {Y : X → K} {d : ℝ} (hd : ∀ x, v.abv (Y x) ≤ Real.exp d) :
    P.price.val L Y ≤ H.val L Y + ↑(t*d) := by
  by_cases hn : Y = 0
  · simp [hn]
  have hr := Set.finite_range Y
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have : Nonempty X := ⟨i⟩
  obtain ⟨j, hj⟩ := v.place.exists_eq_abvMax hr
  have hp : 0 < v.abv (Y j) := hj.symm ▸ v.place.abvMax_pos hr hn
  have hj0 : Y j ≠ 0 := (v.abv.pos_iff.mp hp)
  have hm (x : X) : P.av ((Y j)⁻¹ * Y x) ≤ 1 := by
    rw [show P.av ((Y j)⁻¹ * Y x) = _ from P.av_map ((Y j)⁻¹ * Y x)]
    apply Real.rpow_le_one (v.abv.nonneg _) _ ht.le
    rw [map_mul, map_inv₀, inv_mul_le_one₀ hp]
    exact (v.place.le_abvMax hr x).trans_eq hj.symm
  have hu := P.upper L (T := (Y j)⁻¹ • Y) hm
  rw [H.val_smul, trivAV_eq_one (inv_ne_zero hj0), logBot_one, zero_add] at hu
  have ha : logBot (P.av (Y j)) ≤ ↑(t*d) := by
    rw [show P.av (Y j) = _ from P.av_map _, logBot_of_ne_zero (Real.rpow_pos_of_pos hp t).ne',
      WithBot.coe_le_coe, Real.log_rpow hp]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp hp).mpr (hd j)) ht.le
  calc
    _ = P.price.val L (Y j • ((Y j)⁻¹ • Y)) := by rw [smul_inv_smul₀ hj0]
    _ ≤ _ := by rw [P.price.val_smul, add_comm]; exact add_le_add hu ha

private def infLog (c : K) (v : InfinitePlace K) :=
  (Place.inf v).weight * Real.log (v c)

private def finLog (c : K) (v : FinPlace K) :=
  v.place.weight * Real.log (v.abv c)

private lemma scalar_formula {c : K} (hc : c ≠ 0) :
    Function.HasFiniteSupport (finLog c) ∧ (∑ v, infLog c v) + ∑ᶠ v, finLog c v = 0 := by
  have h : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv c)) := by
    refine (Place.hasFiniteMulSupport hc).subset fun v hv he => hv ?_
    simp [show v.abv c = 1 from he]
  refine ⟨h.preimage Place.fin_injective.injOn, ?_⟩
  exact (Place.finsum_split h).symm.trans (Place.product_formula c)

private lemma arch_smul (Y : X → K) {c : K} (hc : c ≠ 0) (hn : Y ≠ 0) :
    Price.arch (c • Y) = (∑ v, infLog c v) + Price.arch Y := by
  let := Fintype.ofFinite X
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  rw [Price.arch, Price.arch, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : 0 < v c := (Place.inf v).abv.pos hc
  have hy : 0 < Price.archEu v Y := by
    rw [Price.archEu, finsum_eq_sum_of_fintype]
    exact Real.sqrt_pos.mpr <| Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, pow_pos ((Place.inf v).abv.pos hi) 2⟩
  have eu : Price.archEu v (c • Y) = v c * Price.archEu v Y := by
    simp only [Price.archEu, Pi.smul_apply, smul_eq_mul, map_mul, mul_pow, ← mul_finsum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv.le]
  rw [eu, Real.log_mul hv.ne' hy.ne', mul_add]
  rfl

/-- 有限素点の重み付き `log⁺`。空の添字集合も許す。 -/
def finiteCost (Y : X → K) (v : FinPlace K) :=
  v.place.weight * Real.log (v.place.abvMax fun o => Option.elim o 1 Y)

/-- §16 の Λ。無限素点でのノルムは Euclid ノルム。 -/
def cost (Y : X → K) :=
  (∑ v : InfinitePlace K, (Place.inf v).weight * max 0 (Real.log (Price.archEu v Y))) +
    ∑ᶠ v, finiteCost Y v

private lemma finite_cost_support (Y : X → K) : Function.HasFiniteSupport (finiteCost Y) :=
  ((Place.hasFiniteSupport_log_abvMax (Place.finite_range_elim (Set.finite_range Y) 1)).mul_right
    Place.weight).preimage Place.fin_injective.injOn

private lemma finite_cost_nonneg (Y : X → K) (v : FinPlace K) : 0 ≤ finiteCost Y v :=
  mul_nonneg v.place.weight_pos.le <|
    Real.log_nonneg (v.place.one_le_abvMax_elim (Set.finite_range Y))

private lemma cost_le (Y : X → K) (s : Finset (FinPlace K)) :
    Price.arch Y + ∑ v ∈ s, finiteCost Y v ≤ cost Y := by
  unfold cost
  apply add_le_add
  · exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (Place.inf v).weight_pos.le
  · let u := s ∪ (finite_cost_support Y).toFinset
    have hu : Function.support (finiteCost Y) ⊆ (u : Set _) := fun v hv =>
      Finset.mem_union_right _ ((finite_cost_support Y).mem_toFinset.mpr hv)
    rw [finsum_eq_sum_of_support_subset _ hu]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun v _ _ => finite_cost_nonneg Y v)

theorem cost_nonneg (Y : X → K) : 0 ≤ cost Y := by
  exact add_nonneg (Finset.sum_nonneg fun v _ =>
      mul_nonneg (Place.inf v).weight_pos.le (le_max_left _ _))
    (finsum_nonneg (finite_cost_nonneg Y))

/-- 有限素点での比較に生じる差。 -/
def loss (P : H.Sample (.id K) t v) (L : Layout Plane X) (Y : X → K) : ℝ :=
  t * finiteCost Y v - v.place.weight * (P.price.real L Y - H.real L Y)

theorem loss_nonneg (P : H.Sample (.id K) t v) (ht : 0 < t)
    (L : Layout Plane X) {Y : X → K} (hn : Y ≠ 0) : 0 ≤ loss P L Y := by
  let d := v.place.abvMax (fun o => Option.elim o 1 Y)
  have hd (x : X) : v.abv (Y x) ≤ Real.exp (Real.log d) := by
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one
      (v.place.one_le_abvMax_elim (Set.finite_range Y)))]
    exact v.place.le_abvMax (Place.finite_range_elim (Set.finite_range Y) 1) (some x)
  have h := sample_le P ht L hd
  rw [P.price.val_eq_real _ hn, H.val_eq_real _ hn, ← WithBot.coe_add, WithBot.coe_le_coe] at h
  rw [loss, finiteCost, mul_left_comm, sub_nonneg]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h) v.place.weight_pos.le

private lemma scalar_cost (P : H.Sample (.id K) t v) (L : Layout Plane X)
    {Y : X → K} (hn : Y ≠ 0) {c : K} (hc : c ≠ 0) :
    v.place.weight * (P.price.real L (c • Y) - H.real L (c • Y)) =
      t * (finLog c v + finiteCost Y v) - loss P L Y := by
  have e (q : AbsoluteValue K ℝ) (A : PlanePrice q) :
      A.real L (c • Y) = Real.log (q c) + A.real L Y := by
    rw [← WithBot.coe_eq_coe (α := ℝ), WithBot.coe_add,
      ← A.val_eq_real _ (smul_ne_zero hc hn), ← A.val_eq_real _ hn,
      A.val_smul, logBot_of_ne_zero (q.pos hc).ne']
  rw [e _ P.price, e _ H.toPrice, trivAV_eq_one hc, Real.log_one,
    show P.av c = _ from P.av_map c, Real.log_rpow (v.abv.pos hc), finLog, loss]
  ring

/-- 整性を仮定しない一テンソル、任意の有限素点集合での比較。
`P` は `L,Y,t,s` に依存してよい。 -/
theorem comparison (pf : H.ProductFormulaAt (.id K)) (ht : 0 < t)
    (L : Layout Plane X) {Y : X → K} (hn : Y ≠ 0) (s : Finset (FinPlace K)) :
    ∃ P : ∀ v, H.Sample (.id K) t v, (∑ v ∈ s, loss (P v) L Y) ≤ t * cost Y := by
  obtain ⟨D, hD, -, hi⟩ := Place.exists_denominator Y (Set.finite_range Y)
  let c := (D : K)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  obtain ⟨hfin, hsum⟩ := scalar_formula hc
  let u := s ∪ hfin.toFinset
  have hu : Function.support (finLog c) ⊆ (u : Set _) := fun v hv =>
    Finset.mem_union_right _ (hfin.mem_toFinset.mpr hv)
  rw [finsum_eq_sum_of_support_subset _ hu] at hsum
  obtain ⟨Q, hQ⟩ := pf L (T := c • Y) (smul_ne_zero hc hn) hi u ht
  let P (v : FinPlace K) : H.Sample (.id K) t v :=
    if h : v ∈ u then Q ⟨v,h⟩ else (pf.sample_nonempty ht v).some
  have h : 0 ≤ (∑ v ∈ u, (t * (finLog c v + finiteCost Y v) - loss (P v) L Y)) +
      t * Price.arch (c • Y) := by
    have e (v : u) : P v.val = Q v := dite_eq_left v.property
    rw [← Finset.sum_coe_sort]
    refine hQ.trans_eq (congrArg (· + _) (Finset.sum_congr rfl fun v _ => ?_))
    rw [e]
    exact scalar_cost (Q v) L hn hc
  rw [arch_smul Y hc hn, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at h
  refine ⟨P, (Finset.sum_le_sum_of_subset_of_nonneg (show s ⊆ u from Finset.subset_union_left)
    (fun v _ _ => loss_nonneg (P v) ht L hn)).trans ?_⟩
  linarith only [h, congrArg (t * ·) hsum, mul_le_mul_of_nonneg_left (cost_le Y u) ht.le]

/-- `R` は素点の重みの和（個数とは限らない）。 -/
def mass (s : Finset (FinPlace K)) := ∑ v ∈ s, v.place.weight

theorem mass_pos {s : Finset (FinPlace K)} (hs : s.Nonempty) : 0 < mass s :=
  Finset.sum_pos (fun v _ => v.place.weight_pos) hs

/-- 一つの素点で局所値が大域値に十分近い。
後のエントロピー評価では `t` ごとに異なる素点を選んでよい。 -/
theorem good_sample (pf : H.ProductFormulaAt (.id K)) (ht : 0 < t)
    (L : Layout Plane X) {Y : X → K} (hn : Y ≠ 0) {s : Finset (FinPlace K)} (hs : s.Nonempty) :
    ∃ v ∈ s, ∃ P : H.Sample (.id K) t v,
      H.real L Y - t * cost Y / mass s ≤ P.price.real L Y := by
  obtain ⟨P, hP⟩ := comparison pf ht L hn s
  by_contra! h
  have hlt : (∑ v ∈ s, v.place.weight * (t * cost Y / mass s)) < ∑ v ∈ s, loss (P v) L Y := by
    refine Finset.sum_lt_sum_of_nonempty hs fun v hv => ?_
    rw [loss]
    have h₁ := mul_lt_mul_of_pos_left (h v hv (P v)) v.place.weight_pos
    linarith only [h₁, mul_nonneg ht.le (finite_cost_nonneg Y v)]
  rw [← Finset.sum_mul, ← mass, mul_div_cancel₀ _ (mass_pos hs).ne'] at hlt
  exact hlt.not_ge hP

end VojtaGVF.TensorGeometry
