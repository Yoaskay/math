module

public import VojtaGVF.TensorComparison
public import OAI.NumberTheory.ABC.HeightPrice.Close
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
§16 局所近似からエントロピー評価へ。個々の有限素点で戻す操作を変えてよい。
`power` を使って `⊥` も含めて評価し、像が非零であることを得てから対数をとる。
-/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter
namespace VojtaGVF.TensorGeometry

variable {K X Z I J : Type} [Field K] [Finite X] [Finite Z]
  {H : ColdPrice K} {A : Layout Plane X} {B : Layout Plane Z}
  {Y : X → K} {U : Z → K} {S : Finset Plane}
  {a w u : ℝ}

/-- 自然対数による二項エントロピー。Lean の `Real.log 0 = 0` により端点でも使える。 -/
def entropy (u : ℝ) := -u * Real.log u - (1-u) * Real.log (1-u)

/-- §16 の一変数の最適化。`u=0` の場合は無限遠での極限をとる。 -/
theorem optimize {d : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (h : ∀ z : ℝ, 0 < z → Real.exp (-u*z) - Real.exp (-z) ≤ Real.exp (-d)) :
    d ≤ entropy u / (1-u) := by
  have hv := sub_pos.mpr hu'
  rcases hu.eq_or_lt with rfl | hp
  · have he : Real.exp 0 ≤ Real.exp (-d) := by
      have hlim := tendsto_const_nhds (x := Real.exp 0) (f := (atTop : Filter ℝ)) |>.sub
        Real.tendsto_exp_neg_atTop_nhds_zero
      rw [sub_zero] at hlim
      exact le_of_tendsto hlim ((eventually_gt_atTop 0).mono fun z hz => by simpa using h z hz)
    simpa [entropy] using (neg_nonneg.mp (Real.exp_le_exp.mp he))
  let z := -Real.log u / (1-u)
  have hz : 0 < z := div_pos (neg_pos.mpr (Real.log_neg hp hu')) hv
  have he : z * (1-u) = -Real.log u := div_mul_cancel₀ _ hv.ne'
  have hs : Real.exp (Real.log (1-u) + -u*z) ≤ Real.exp (-d) := by
    have h' := h z hz
    rw [show -z = Real.log u + -u*z by linarith only [he], Real.exp_add,
      Real.exp_log hp] at h'
    rw [Real.exp_add, Real.exp_log hv, sub_mul, one_mul]
    exact h'
  rw [le_div_iff₀ hv, entropy]
  linarith only [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mp hs) hv.le, congrArg (u * ·) he]

private def power (w : ℝ) (x : WithBot ℝ) := expBot (scaleBot w⁻¹ x)

private lemma power_coe (w d : ℝ) : power w d = Real.exp (d / w) := by
  rw [power, scaleBot_coe, expBot_coe, div_eq_inv_mul]

private lemma power_mono (hw : 0 < w) : Monotone (power w) :=
  expBot_strictMono.monotone.comp (scaleBot_mono (inv_nonneg.mpr hw.le))

private lemma power_add {v : AbsoluteValue K ℝ} (P : PlanePrice v)
    (hs : S.Nonempty) (hA : A.supp ⊆ S) (hw : 0 < Flat.width S) (V : X → K) :
    power (Flat.width S) (P.val A Y) ≤
      power (Flat.width S) (P.val A V) + power (Flat.width S) (P.val A (Y - V)) := by
  let T (i : Bool) := if i then (Y - V) else V
  have e : ∑ i, T i = Y := by simp [T]
  have h := P.val_sum_le_soft hs hA T
  rw [e] at h
  refine (power_mono hw h).trans_eq ?_
  rw [power, expBot_soft hw.ne', Fintype.sum_bool, add_comm]
  rfl

variable [NumberField K] {t : ℝ} {v : FinPlace K} {s : Finset (FinPlace K)}

private lemma local_estimate (P : H.Sample (.id K) t v)
    (hs : S.Nonempty) (hA : A.supp ⊆ S) (hw : 0 < Flat.width S)
    (ha : 0 < a) (ht : 0 < t) (hn : Y ≠ 0) (hi : ∀ x, v.abv (Y x) ≤ 1)
    {V : X → K} (he : ∀ x, v.abv (Y x - V x) ≤ Real.exp (-a))
    (hV : H.val A V ≤ H.val B U) (hE : H.val A (Y - V) ≤ H.val A Y) :
    Real.exp (P.price.real A Y / Flat.width S) ≤
      power (Flat.width S) (H.val B U) +
        Real.exp ((H.real A Y + t * -a) / Flat.width S) := by
  have hv (x : X) : v.abv (V x) ≤ Real.exp 0 := by
    rw [Real.exp_zero]
    have hx := v.isNonarchimedean (Y x) (-(Y x - V x))
    rw [AbsoluteValue.map_neg, ← sub_eq_add_neg, sub_sub_cancel] at hx
    exact hx.trans (max_le (hi x) ((he x).trans (Real.exp_le_one_iff.mpr (by linarith))))
  have h₁ := sample_le P ht A hv
  rw [mul_zero, WithBot.coe_zero, add_zero] at h₁
  have h₂ := sample_le P ht A (Y := Y - V) he
  rw [← power_coe, ← P.price.val_eq_real _ hn, ← power_coe, WithBot.coe_add,
    ← H.val_eq_real _ hn]
  exact (power_add P.price hs hA hw V).trans (add_le_add
    (power_mono hw (h₁.trans hV)) (power_mono hw (h₂.trans (add_le_add_left hE _))))

/-- 局所近似が存在するときの量的評価。ここでは大域での三つの単調性を
明示する。後でこれらを一点での行列操作から導く。 -/
theorem approximation (pf : H.ProductFormulaAt (.id K)) (hn : Y ≠ 0)
    (hs : S.Nonempty) (hA : A.supp ⊆ S) (hw : 0 < Flat.width S)
    (ha : 0 < a) (hset : s.Nonempty) (hi : ∀ v ∈ s, ∀ x, v.abv (Y x) ≤ 1)
    (hU : H.val B U ≤ H.val A Y)
    (hV : ∀ v ∈ s, ∃ V : X → K, (∀ x, v.abv (Y x - V x) ≤ Real.exp (-a)) ∧
      H.val A V ≤ H.val B U ∧ H.val A (Y - V) ≤ H.val A Y)
    (hu : cost Y / (mass s * a) < 1) :
    let r := cost Y / (mass s * a)
    U ≠ 0 ∧ 0 ≤ H.real A Y - H.real B U ∧
      H.real A Y - H.real B U ≤ Flat.width S * entropy r / (1-r) := by
  intro r
  have hr := mass_pos hset
  let w := Flat.width S
  let q := H.real A Y / w
  have h (z : ℝ) (hz : 0 < z) : Real.exp (-r*z) - Real.exp (-z) ≤
      power w (H.val B U) / Real.exp q := by
    let θ := z * w / a
    have ht : 0 < θ := div_pos (mul_pos hz hw) ha
    obtain ⟨v, hv, P, hP⟩ := good_sample pf ht A hn hset
    obtain ⟨V, he, h₁, h₂⟩ := hV v hv
    have hlocal := local_estimate P hs hA hw ha ht hn (hi v hv) he h₁ h₂
    have eq : q + -r*z = (H.real A Y - θ * cost Y / mass s) / w := by
      dsimp only [θ, q, r, w]
      field_simp
      ring
    have eq' : q + -z = (H.real A Y + θ * -a) / w := by
      dsimp only [θ, q, w]
      field_simp
    rw [le_div_iff₀ (Real.exp_pos q), mul_comm, mul_sub, ← Real.exp_add,
      ← Real.exp_add, eq, eq', sub_le_iff_le_add]
    exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hP hw.le)).trans hlocal
  have hne : U ≠ 0 := by
    intro hzero
    have hbad := h 1 zero_lt_one
    simp [hzero, power] at hbad
    linarith
  have hsign : H.real B U ≤ H.real A Y := by
    rwa [H.val_eq_real _ hn, H.val_eq_real _ hne, WithBot.coe_le_coe] at hU
  refine ⟨hne, sub_nonneg.mpr hsign, ?_⟩
  have hr0 : 0 ≤ r := div_nonneg (cost_nonneg Y) (mul_pos hr ha).le
  rw [mul_div_assoc, mul_comm, ← div_le_iff₀ hw]
  apply optimize hr0 hu
  intro z hz
  refine (h z hz).trans_eq ?_
  rw [H.val_eq_real _ hne, power_coe, ← Real.exp_sub]
  congr 1
  dsimp only [q, w]
  ring

variable [Fintype I] [Fintype J]

/-- 一点にあるすべての添字を `I` にまとめ、その添字に行列を作用させる。 -/
def act (M : Matrix J I K) (D : I × X → K) : J × X → K :=
  fun y => ∑ i, M y.1 i * D (i,y.2)

omit [NumberField K] [Finite X] in
theorem error_matrix (M : Matrix J I K) (N : Matrix I J K) (D : I × X → K) :
    D - act N (act M D) = act (1 - N * M) D := by
  funext ⟨i,x⟩
  simp only [act, Pi.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := I)) (t := Finset.univ (α := J))]
  simp

omit [NumberField K] in
theorem act_le (H : ColdPrice K) (L : Layout Plane X) (p : Plane)
    (M : Matrix J I K) (D : I × X → K) :
    H.val ((Layout.atom p J).prod L) (act M D) ≤
      H.val ((Layout.atom p I).prod L) D := by
  refine H.val_le_of_pull_contract (Layout.atom p I) (fun y => (y.2,y.1.2))
    (fun y => M y.1.1 y.2) (fun _ _ _ h => ⟨h.2,h.1.2⟩) (Layout.At.pure (s := p) ?_)
    (fun _ => trivAV_le_one _) (fun y => Finset.sum_congr rfl fun _ _ => mul_comm ..)
  intro x y h
  exact congrArg₂ (fun i j => M i j) (h.1.1 rfl) (h.2 rfl)

/-- 基礎体を決めた段階で選ぶ。同じ `H` を全ての配置・標的・素点集合に使う。 -/
def heightPrice (K : Type) [Field K] [NumberField K] : ColdPrice K :=
  (OAI.NumberTheory.ABC.HeightPrice.exists_price K).choose

theorem heightPrice_formula (K : Type) [Field K] [NumberField K] :
    (heightPrice K).ProductFormulaAt (.id K) :=
  (OAI.NumberTheory.ABC.HeightPrice.exists_price K).choose_spec.2

/-- §16 のエントロピー補題。戻す行列 `N` は各素点で選び直してよい。
行列の係数に高さ制限を課さず、像の非消滅も結論とする。 -/
theorem entropy_bound {p : Plane} (hp : p ∈ S) (hA : A.supp ⊆ S)
    (hw : 0 < Flat.width S) (ha : 0 < a) (hset : s.Nonempty)
    {D : I × X → K} (hn : D ≠ 0) (hi : ∀ v ∈ s, ∀ x, v.abv (D x) ≤ 1)
    (M : Matrix J I K)
    (he : ∀ v ∈ s, ∃ N : Matrix I J K,
      ∀ x, v.abv (D x - act N (act M D) x) ≤ Real.exp (-a))
    (hu : cost D / (mass s * a) < 1) :
    let H := heightPrice K
    let r := cost D / (mass s * a)
    let Δ := H.real ((Layout.atom p I).prod A) D -
      H.real ((Layout.atom p J).prod A) (act M D)
    act M D ≠ 0 ∧ 0 ≤ Δ ∧ Δ ≤ Flat.width S * entropy r / (1-r) := by
  apply approximation (heightPrice_formula K) hn ⟨p,hp⟩
    ((Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr hp)) hA))
    hw ha hset hi (act_le _ _ _ M D) _ hu
  intro v hv
  obtain ⟨N, hN⟩ := he v hv
  refine ⟨_, hN, act_le _ _ _ N _, ?_⟩
  rw [error_matrix]
  exact act_le _ _ _ _ _

end VojtaGVF.TensorGeometry
