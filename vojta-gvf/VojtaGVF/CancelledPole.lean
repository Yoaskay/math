module

public import VojtaGVF.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Module KaehlerDifferential
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace VojtaGVF.MovingLine
open Adelic Sequences Joint Projective Cotangent

section Detection
variable {ι I E : Type} [Field E] [Fintype I] {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ) (v : A.V)
local notation "N" => A.G.abs v
local notation "Site" => Σ _ : ι, Place ℚ

/-- The usual signed order for the norm |p| = 1/p. At infinity and on
zero it is set to zero. -/
def order (w : Place ℚ) (x : ℚ) : ℤ :=
  if hp : 0 < step w then -(ticks w x hp).choose else 0

lemma order_eq (w : Place ℚ) (x : ℚ) (hp : 0 < step w) :
    Real.log (w.abv x) = -(order w x : ℝ) * step w := by
  rw [order,dite_eq_left hp,Int.cast_neg,neg_neg]
  exact (ticks w x hp).choose_spec

def residue (n : I → ℤ) (q : I → E) : E := ∑ i, (n i : E) * q i

/-- A primitive representative of the line pairs nontrivially with the
Euler vector modulo p. The definition is invariant under scaling q. -/
def Detect (w : Place ℚ) (x q : I → ℚ) : Prop :=
  0 < normMax w.abv q ∧
    w.abv (residue (order w ∘ x) q) = normMax w.abv q

open scoped Classical in
def fee (w : Place ℚ) (x q : I → ℚ) : ℝ :=
  if Detect w x q then step w else 0

lemma fee_nonneg (w : Place ℚ) (x q : I → ℚ) : 0 ≤ fee w x q := by
  unfold fee
  split
  · exact step_nonneg _
  · exact le_rfl

lemma fee_le (w : Place ℚ) (x q : I → ℚ) : fee w x q ≤ penalty w x := by
  unfold fee
  split
  next h =>
    refine le_of_eq ?_
    rw [penalty, ite_eq_right]
    intro hu
    have hz : ∀ i, order w (x i) = 0 := by
      intro i
      by_cases hp : 0 < step w
      · have e := order_eq w (x i) hp
        rw [hu,Real.log_one] at e
        have hc := (mul_eq_zero.mp e.symm).resolve_right hp.ne'
        exact Int.cast_eq_zero.mp (neg_eq_zero.mp hc)
      · rw [order,dite_eq_right hp]
    have h' : residue (order w ∘ x) q = 0 := by simp [residue,hz]
    exact h.1.ne (by rw [← h.2,h',map_zero])
  · exact penalty_nonneg _ _

lemma step_limit (hv : 0 < A.τ v) :
    Tendsto (fun z : Site => step z.2 / A.scl z) (A.spot v) (𝓝 (A.τ v)) := by
  simp_rw [Stage.arithmetic_step]
  exact A.step_lim hv

/-- At a positive limiting step there is no rounding ambiguity. -/
lemma exact_multiple (hv : 0 < A.τ v) {c : (Site) → ℝ} {n : ℤ}
    (hl : Tendsto (fun z => c z / A.scl z) (A.spot v) (𝓝 ((n : ℝ) * A.τ v)))
    (ht : ∀ z, multiple (step z.2) (c z)) :
    ∀ᶠ z in A.spot v, 0 < step z.2 ∧ c z = (n : ℝ) * step z.2 := by
  have hs := step_limit A v hv
  have hh : Tendsto (fun z => c z / step z.2) (A.spot v) (𝓝 (n : ℝ)) := by
    have h := hl.div hs hv.ne'
    rw [mul_div_cancel_right₀ _ hv.ne'] at h
    exact h.congr fun z => div_div_div_cancel_right₀ (A.scl_pos z).ne' _ _
  filter_upwards [hs.eventually_const_lt hv,
    hh.eventually_const_lt (sub_one_lt _), hh.eventually_lt_const (lt_add_one _)] with z hp lo hi
  have hp' := (div_pos_iff_of_pos_right (A.scl_pos z)).mp hp
  obtain ⟨m,hm⟩ := ht z hp'
  rw [hm,mul_div_cancel_right₀ _ hp'.ne'] at lo hi
  have he : m = n :=
    le_antisymm (Int.lt_add_one_iff.mp (by exact_mod_cast hi))
      (Int.sub_one_lt_iff.mp (by exact_mod_cast lo))
  exact ⟨hp',he ▸ hm⟩

lemma stable_order (hv : 0 < A.τ v) (x : E) {X : ι → ℚ} (hx : Ultrafield.mk X = φ x) :
    ∃ n : ℤ, Real.log (N x) = -(n : ℝ) * A.τ v ∧
      ∀ᶠ z : Site in A.spot v, order z.2 (X z.1) = n := by
  obtain ⟨n,hn⟩ := A.ticks_rational (rationalImage φ) v x hv
  change Real.log (N x) = _ at hn
  refine ⟨-n,by rw [Int.cast_neg,neg_neg,hn],?_⟩
  have h := A.val_lim v hx
  rw [hn] at h
  filter_upwards [exact_multiple A v hv h (fun z => ticks _ _)] with z hz
  have he := hz.2
  rw [order_eq _ _ hz.1] at he
  have : -(order z.2 (X z.1) : ℝ) = n := mul_right_cancel₀ hz.1.ne' he
  exact Int.cast_inj (α := ℝ) |>.mp (by rw [Int.cast_neg,← this,neg_neg])

lemma residue_rep {q : I → E} {Y : I → ι → ℚ} (hY : ∀ i, Ultrafield.mk (Y i) = φ (q i))
    (n : I → ℤ) : Ultrafield.mk (fun j => residue n (fun i => Y i j)) = φ (residue n q) := by
  have he : (fun j => residue n (fun i => Y i j)) = ∑ i, (n i : ι → ℚ) * Y i := by
    funext j
    simp [residue,Finset.sum_apply]
  rw [he,residue,map_sum,map_sum]
  simp only [map_mul,map_intCast,hY]

/-- If the residue pairing has full norm, the finite places really
detect the moving line. No term is charged for two cancelling residues. -/
theorem detected (hv : 0 < A.τ v)
    {x q : I → E} {X Y : I → ι → ℚ} (hq : q ≠ 0)
    (hX : ∀ i, Ultrafield.mk (X i) = φ (x i)) (hY : ∀ i, Ultrafield.mk (Y i) = φ (q i)) :
    ∃ n : I → ℤ, (∀ i, Real.log (N (x i)) = -(n i : ℝ) * A.τ v) ∧
      (N (residue n q) = normMax N q →
        ∀ᶠ z : Site in A.spot v,
          Detect z.2 (fun i => X i z.1) (fun i => Y i z.1)) := by
  choose n hn ht using fun i => stable_order A v hv (x i) (hX i)
  refine ⟨n,hn,fun h => ?_⟩
  have he : residue n q ≠ 0 := (map_ne_zero N).mp (h.trans_gt (pos N hq)).ne'
  have hr := residue_rep hY n
  have T := (Test.log A hr).sub (logMaxTest A hq hY)
  have hl := T.lim v
  rw [h, show Real.log (normMax N q) - logMax N q = (↑(0 : ℤ) : ℝ) * A.τ v by
    simp [normMax,logMax]] at hl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hq
  filter_upwards [eventually_all.mpr ht, exact_multiple A v hv hl T.ticks,
    A.eventual_pos v hr he, A.eventual_pos v (hY j) hj] with z hzt hz hp hj'
  have em : order z.2 ∘ (fun i => X i z.1) = n := funext hzt
  have hm := hj'.trans_le (Stage.upper z.2.abv (fun i => Y i z.1) j)
  refine ⟨hm,?_⟩
  rw [em]
  have hz' := hz.2
  rw [Int.cast_zero,zero_mul,sub_eq_zero] at hz'
  exact Real.log_injOn_pos hp hm hz'

end Detection

section CancelledPole
variable {ι I E : Type} [Field E] [CharZero E] [Fintype I] {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ) (v : A.V)
local notation "N" => A.G.abs v
local notation "Site" => Σ _ : ι, Place ℚ

private lemma split_log (d : Tangent E) (x t : E) (hx : x ≠ 0) (ht : t ≠ 0) (n : ℤ) :
    d x / x = d (x / t ^ n) / (x / t ^ n) + n * (d t / t) := by
  have hz : d (t ^ n) / t ^ n = (n : E) * (d t / t) := by
    rw [d.leibniz_zpow,← Int.cast_smul_eq_zsmul E,smul_eq_mul,smul_eq_mul,
      zpow_sub₀ ht,zpow_one]
    have hn := zpow_ne_zero n ht
    field_simp
  rw [← hz,← eval_log,← eval_log,← eval_log,dlog_div _ hx (zpow_ne_zero _ ht),map_sub,sub_add_cancel]

omit [CharZero E] in
lemma discrete_lt (hv : 0 < A.τ v) {a b : E} (hlt : N a < N b) :
    N a ≤ N b * Real.exp (- A.τ v) := by
  have bp := ((A.G.abs v).nonneg _).trans_lt hlt
  by_cases ha : a = 0
  · rw [ha,map_zero]
    exact (mul_pos bp (Real.exp_pos _)).le
  have ap := (A.G.abs v).pos ha
  obtain ⟨n,hn⟩ := A.ticks_rational (rationalImage φ) v (a / b) hv
  change Real.log (N (a / b)) = (n : ℝ) * A.τ v at hn
  rw [map_div₀, Real.log_div ap.ne' bp.ne'] at hn
  have h : (n : ℝ) * A.τ v < 0 :=
    hn ▸ sub_neg.mpr ((Real.log_lt_log_iff ap bp).mpr hlt)
  have hn' : n < 0 := by exact_mod_cast neg_of_mul_neg_left h hv.le
  have e : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  rw [← Real.log_le_log_iff ap (mul_pos bp (Real.exp_pos _)),
    Real.log_mul bp.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith [mul_le_mul_of_nonneg_right e hv.le]

omit [CharZero E] in
private lemma comb_le {q : I → E} (hq : q ≠ 0) (f : I → E) (hf : ∀ i, N (f i) ≤ 1) :
    N (∑ i, q i * f i) ≤ normMax N q := by
  have : Nonempty I := (Function.ne_iff.mp hq).nonempty
  apply ((A.G.nonarch v).apply_sum_le_sup Finset.univ_nonempty).trans
  apply Finset.sup'_le
  intro i _
  rw [map_mul]
  exact (mul_le_of_le_one_right ((A.G.abs v).nonneg _) (hf i)).trans (Stage.upper _ _ i)

variable {x q : I → E} {t : E} {d : Tangent E} {c : ℝ}

/-- A single common pole. If its residue drops strictly in norm, it
drops by at least a full step and cancels the entire denominator. -/
theorem cancelled (hv : 0 < A.τ v) (ht : N t = Real.exp (-A.τ v))
    (hq : q ≠ 0) (n : I → ℤ) (hd : Ball A v d) (hc : 0 ≤ c)
    (pay : N (residue n q) = normMax N q → A.τ v ≤ c) :
    N (residue n q * (d t / t)) ≤ normMax N q * Real.exp c := by
  have : Nonempty I := (Function.ne_iff.mp hq).nonempty
  have hp := ht.symm ▸ Real.exp_pos (-A.τ v)
  have he := ht.trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le))
  have hr : N (d t) ≤ 1 := by
    have g := regular A v hd t he
    change N (d.liftKaehlerDifferential (D ℚ E t)) ≤ 1 at g
    rwa [Derivation.liftKaehlerDifferential_comp_D] at g
  have hu : N (residue n q) ≤ normMax N q := by
    rw [residue]
    simp_rw [mul_comm (↑_ : E)]
    exact comb_le A v hq (fun i => ↑(n i)) fun _ =>
      (A.G.nonarch v).apply_intCast_le_one (map_zero_le _ 1) (map_one _) (map_neg_eq_map _)
  rw [map_mul,map_div₀,← mul_div_assoc,div_le_iff₀ hp]
  refine (mul_le_of_le_one_right ((A.G.abs v).nonneg _) hr).trans ?_
  rcases hu.eq_or_lt with h|h
  · rw [ht,mul_assoc,← Real.exp_add]
    exact hu.trans (le_mul_of_one_le_right (pos N hq).le
      (Real.one_le_exp (by simpa only [← sub_eq_add_neg] using sub_nonneg.mpr (pay h))))
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun i => N (q i))
  change N (q i) = normMax N q at hi
  rw [ht]
  exact (discrete_lt A v hv (h.trans_eq hi.symm)).trans (mul_le_mul_of_nonneg_right
    (hi.trans_le (le_mul_of_one_le_right (pos N hq).le (Real.one_le_exp hc))) (Real.exp_pos _).le)

theorem local_bound (hx : ∀ i, x i ≠ 0) (hq : q ≠ 0) (hd : Ball A v d) (hc : 0 ≤ c)
    (pin : 0 < A.τ v → ∀ i, N (x i) ≠ 1 → N t = Real.exp (-A.τ v))
    (paid : 0 < A.τ v → ∃ n : I → ℤ, (∀ i, Real.log (N (x i)) = -(n i : ℝ) * A.τ v) ∧
      (N (residue n q) = normMax N q → A.τ v ≤ c)) :
    N (∑ i, q i * (d (x i) / x i)) ≤ Real.exp (logMax N q + c) := by
  change _ ≤ Real.exp (Real.log (normMax N q) + c)
  rw [Real.exp_add,Real.exp_log (pos N hq)]
  have hl := le_mul_of_one_le_right (pos N hq).le (Real.one_le_exp hc)
  by_cases hu : A.τ v = 0 ∨ ∀ i, N (x i) = 1
  · exact (comb_le A v hq (fun i => d (x i) / x i)
      (fun i => hd _ (hu.imp_right fun h => h i))).trans hl
  obtain ⟨h₁,h₂⟩ := not_or.mp hu
  have hv := (A.τ_nonneg v).lt_of_ne (Ne.symm h₁)
  obtain ⟨i,hi⟩ := not_forall.mp h₂
  have ht := pin hv i hi
  obtain ⟨n,hn,pay⟩ := paid hv
  have tp : 0 < N t := ht.symm ▸ Real.exp_pos _
  have tn : t ≠ 0 := (map_ne_zero N).mp tp.ne'
  let y i := x i / t ^ n i
  have hy (i) : N (y i) = 1 := by
    have e : N (x i) = N t ^ n i := by
      apply Real.log_injOn_pos ((A.G.abs v).pos (hx i)) (zpow_pos tp _)
      rw [Real.log_zpow,ht,Real.log_exp,hn,neg_mul,mul_neg]
    rw [show y i = _ from rfl,map_div₀,map_zpow₀,e,div_self (zpow_pos tp _).ne']
  have e : ∑ i, q i * (d (x i) / x i) =
      ∑ i, q i * (d (y i) / y i) + residue n q * (d t / t) := by
    rw [residue,Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [split_log d _ t (hx i) tn (n i),mul_add,mul_comm (↑(n i) : E) (q i),mul_assoc]
  rw [e]
  exact (A.G.nonarch v _ _).trans (max_le ((comb_le A v hq (fun i => d (y i) / y i)
    fun i => hd _ (.inr (hy i))).trans hl) (cancelled A v hv ht hq n hd hc pay))

end CancelledPole

section VariableForm
variable {ι I J K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E] [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ) (v : A.V)
local notation "N" => A.G.abs v
local notation "Site" => Σ _ : ι, Place ℚ

/-- The matrix of the dlog frame in fixed coordinates, acting on
coefficients of a covector. Rows correspond to the dlog forms. -/
def coords (B : Basis I K Ω[K⁄ℚ]) (x : I → K) (f : K →+* E) (q : I → E) (i : I) : E :=
  ∑ k, q k * f (B.repr (dlog ℚ (x k)) i)

variable (B : Basis I K Ω[K⁄ℚ]) (t : I → E)
local notation "θ" => algebraMap K E

/-- A moving covector over E, tested against a derivation of E. -/
def form : MultilinearMap E (fun _ : Unit => Tangent E) E :=
  MultilinearMap.ofSubsingleton E _ _ ()
    ((LinearMap.applyₗ (∑ i, t i • change K E (B i))).comp (dual E).toLinearMap)

lemma form_apply (d : Unit → Tangent E) :
    form B t d = ∑ i, t i * dual E (d ()) (change K E (B i)) := by
  change dual E (d ()) (∑ i, t i • change K E (B i)) = _
  simp [map_sum,smul_eq_mul]

theorem form_ne (ht : t ≠ 0) : form B t ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
  obtain ⟨g,hg⟩ := exists_extend_dual E ((Algebra.linearMap K E).comp (B.coord i))
  let d := fun _ : Unit => (dual E).symm g
  have h (j) : dual E (d ()) (change K E (B j)) = if i = j then 1 else 0 := by
    rw [show dual E (d ()) = g from (dual E).apply_symm_apply _]
    change g (KaehlerDifferential.map ℚ ℚ K E (B j)) = _
    rw [hg]
    simp [Basis.coord_apply,Finsupp.single_apply,eq_comm]
  intro he
  have h0 : form B t d = 0 := by rw [he]; rfl
  rw [form_apply] at h0
  exact hi (by simpa [h] using h0)

lemma chart_eval {x : I → K} {q : I → E} (h : coords B x θ q = t)
    (d : Unit → Tangent E) :
    form B t d = ∑ i, q i * (d () (θ (x i)) / θ (x i)) := by
  rw [form_apply,← h]
  simp only [coords,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum,← eval_log,← map_dlog ℚ E]
  congr 1
  have e := congrArg (fun y => dual E (d ()) (change K E y)) (B.sum_repr (dlog ℚ (x k)))
  simp only [map_sum,LinearMap.map_smulₛₗ,map_smul,smul_eq_mul] at e
  exact e

end VariableForm

section IntegralLine
variable {ι I J K E : Type} [Field K] [CharZero K] [Field E] [CharZero E] [Algebra K E] [Fintype I] [Fintype J] {u : Ultrafilter ι} {H : ι → ℝ}
  {φ : E →+* Q u} (A : ArithmeticLimit u H (Rational ι) φ) (v : A.V)
local notation "N" => A.G.abs v
local notation "Site" => Σ _ : ι, Place ℚ

variable (B : Basis I K Ω[K⁄ℚ]) {x : J → I → K} {q : J → I → E} {t : I → E}
  {X Y : J → I → ι → ℚ} (sel : ι → Place ℚ → J)
local notation "θ" => algebraMap K E

def logStage (Y : J → I → ι → ℚ) (z : Site) :=
  logMax z.2.abv (fun i => Y (sel z.1 z.2) i z.1)

def priceStage (X Y : J → I → ι → ℚ) (z : Site) :=
  fee z.2 (fun i => X (sel z.1 z.2) i z.1) (fun i => Y (sel z.1 z.2) i z.1)

/-- The coefficient of the moving line in each frame is a genuine
coefficient, without any ignored place-dependent scalar. -/
lemma bound_at (hx : ∀ j i, x j i ≠ 0) (ht : t ≠ 0)
    (h : ∀ j, coords B (x j) θ (q j) = t) {m : E}
    (pin : Pins A m (fun p : J × I => θ (x p.1 p.2)))
    (hX : ∀ j i, Ultrafield.mk (X j i) = φ (θ (x j i)))
    (hY : ∀ j i, Ultrafield.mk (Y j i) = φ (q j i))
    {a c : ℝ}
    (ha : Tendsto (fun z => logStage sel Y z / A.scl z) (A.spot v) (𝓝 a))
    (hc : Tendsto (fun z => priceStage sel X Y z / A.scl z) (A.spot v) (𝓝 c))
    (d : Unit → Tangent E) (hd : ∀ i, Ball A v (d i)) :
    N (form B t d) ≤ Real.exp (a + c) := by
  obtain ⟨j,hj⟩ := stable_value (A.spot v) (fun z => sel z.1 z.2)
  have hq : q j ≠ 0 := by
    intro he
    exact ht ((h j).symm.trans (by simp [coords,he,funext_iff]))
  have he : logMax N (q j) = a := by
    apply tendsto_nhds_unique _ ha
    refine ((logMaxTest A hq (hY j)).lim v).congr' ?_
    filter_upwards [hj] with z hz
    rw [logStage,hz]
  have cp : 0 ≤ c := ge_of_tendsto' hc fun z => div_nonneg (fee_nonneg ..) (A.scl_pos z).le
  rw [← he,chart_eval B t (h j)]
  refine local_bound A v (x := θ ∘ x j) (t := m) (fun i => (map_ne_zero θ).mpr (hx j i))
    hq (hd ()) cp (fun hv i => pin v hv (j,i) ((map_ne_zero θ).mpr (hx j i))) fun hv => ?_
  obtain ⟨n,hn,hpay⟩ := detected A v hv hq (hX j) (hY j)
  refine ⟨n,hn,fun hu => le_of_eq ?_⟩
  apply tendsto_nhds_unique _ hc
  refine (step_limit A v hv).congr' ?_
  filter_upwards [hj,hpay hu] with z hz hd'
  rw [priceStage,hz,fee,ite_eq_left hd']

/-- Minus the sum of the log norms of a fixed representative. -/
def lineDegree (sel : Place ℚ → J) (q : J → I → ℚ) :=
  -∑ᶠ w : Place ℚ, logMax w.abv (q (sel w))

/-- Each detected prime is counted once, regardless of multiplicities. -/
def count (sel : Place ℚ → J) (x q : J → I → ℚ) :=
  ∑ᶠ w : Place ℚ, fee w (x (sel w)) (q (sel w))

def atIndex (X : J → I → ι → ℚ) (n : ι) (j : J) (i : I) := X j i n

theorem integral [Algebra.EssFiniteType ℚ E] (jac : A.Jacobian)
    (hx : ∀ j i, x j i ≠ 0) (ht : t ≠ 0)
    (h : ∀ j, coords B (x j) θ (q j) = t) {m : E}
    (pin : Pins A m (fun p : J × I => θ (x p.1 p.2)))
    (hX : ∀ j i, Ultrafield.mk (X j i) = φ (θ (x j i)))
    (hY : ∀ j i, Ultrafield.mk (Y j i) = φ (q j i)) :
    ∃ r : ℝ, 0 ≤ r ∧ Tendsto (fun n =>
      (count (sel n) (atIndex X n) (atIndex Y n) - lineDegree (sel n) (atIndex Y n)) / H n)
        u (𝓝 r) := by
  have := countableField E
  have : FiniteDimensional E (Derivation ℚ E E) :=
    FiniteDimensional.of_injective (dual E).toLinearMap (dual E).injective
  obtain ⟨steps,hj⟩ := jac (RingHom.id E) (rationalImage φ)
  have qn (j) : q j ≠ 0 := by
    intro he
    exact ht ((h j).symm.trans (by simp [coords,he,funext_iff]))
  have c₀ : ArithmeticLimit.Controlled u A.ρ (logStage sel Y) :=
    ArithmeticLimit.Controlled.cases (fun j => (logMaxTest A (qn j) (hY j)).ctrl)
      (.of_forall fun i w => .inr ⟨sel i w,le_rfl⟩)
  have c₁ : ArithmeticLimit.Controlled u A.ρ (priceStage sel X Y) := by
    refine ArithmeticLimit.Controlled.cases (fun j => (penaltyTest A (θ ∘ x j)
      (fun i => (map_ne_zero θ).mpr (hx j i)) (hX j)).ctrl) (.of_forall fun i w =>
        .inr ⟨sel i w,?_⟩)
    rw [priceStage,abs_of_nonneg (fee_nonneg ..),abs_of_nonneg (penalty_nonneg ..)]
    exact fee_le _ _ _
  obtain ⟨a,ia,ha,ta⟩ := A.integral c₀
  obtain ⟨c,ic,hc,tc⟩ := A.integral c₁
  refine ⟨∫ v, a v + c v ∂A.G.μ, ?_,?_⟩
  · exact tensorBound InvariantTheory.tensorPrinciple dlogIsometry E A.V ℚ
      (ArithmeticLimit.restrict A.G (RingHom.id E)) A.τ (.of_forall (rational_le A))
      steps hj _ (form B t) (form_ne B t ht) _ (ia.add ic)
      (.of_forall fun v => bound_at A v B sel hx ht h pin hX hY (ha v) (hc v))
  rw [integral_add ia ic]
  refine (ta.add tc).congr fun n => ?_
  change (∑ᶠ w : Place ℚ, w.weight * logStage sel Y ⟨n,w⟩) / H n +
    (∑ᶠ w : Place ℚ, w.weight * priceStage sel X Y ⟨n,w⟩) / H n = _
  simp only [← add_div, Place.rat_weight,one_mul,count,lineDegree,sub_neg_eq_add]
  rw [add_comm]
  rfl

end IntegralLine

end VojtaGVF.MovingLine
