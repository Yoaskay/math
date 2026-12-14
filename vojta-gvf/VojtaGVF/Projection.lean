module

public import VojtaGVF.FixedCompositum
public import VojtaGVF.PrimeWindow
public import VojtaGVF.Normalization
import all VojtaGVF.Window
import Mathlib.Tactic.Positivity

/-!
評価体の有限拡大に伴うファイバー間の射影と測度。
`project_sections` は相対分岐指数を掛けた切断計数の測度の等式。
`count_limit` と `fixed_limit` はこの補正をしない積分値を比較する。
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Module
open scoped Classical ENNReal
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit (Controlled)

namespace VojtaGVF.Tower
open Adelic Distribution Joint Different
variable {ι : Type} {F G : ι → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
  [∀ n, Field (G n)] [∀ n, NumberField (G n)] {H : ι → ℝ} {u : Ultrafilter ι} {r : ℕ}
  (j : ∀ n, F n →+* G n)

/-- 各段階で場所を下の体に制限する。 -/
def below (z : Site G) : Site F := ⟨z.1,z.2.comap (j z.1)⟩

def projection (u : Ultrafilter ι) : C(Fibre u G, Fibre u F) := by
  have h (w : Fibre u G) : (w.val.map (below j)).map Sigma.fst = u := by
    rw [Ultrafilter.map_map]
    exact w.property
  exact ⟨fun w => ⟨_,h w⟩, ((Distribution.continuous_map (below j)).comp
    (continuous_subtype_val (p := fun w : Ultrafilter (Site G) => w.map Sigma.fst = u))).subtype_mk h⟩

theorem onto (u : Ultrafilter ι) : Function.Surjective (projection j u) := by
  choose t ht using fun (n : ι) => Place.comap_surjective (j n)
  let lift : Site F → Site G := fun z => ⟨z.1,t z.1 z.2⟩
  have hl : below j ∘ lift = id := by
    funext z
    simp [below, lift, ht]
  intro v
  refine ⟨⟨v.val.map lift, by rw [Ultrafilter.map_map]; exact v.property⟩, Subtype.ext ?_⟩
  change Ultrafilter.map (below j) (v.val.map lift) = v.val
  rw [Ultrafilter.map_map, hl, Ultrafilter.map_id]

omit [∀ n, NumberField (F n)] [∀ n, NumberField (G n)] in
theorem projects (v : Fibre u G) :
    Tendsto (below j) v.val (projection j u v).val := tendsto_map

private lemma weighted (n : ι) (f : Place (F n) → ℝ) (hf : Function.HasFiniteSupport f) :
    (∑' w : Place (G n), w.weight * f (w.comap (j n))) =
      ∑' v : Place (F n), v.weight * f v := by
  have h₁ : Function.HasFiniteSupport (fun v => v.weight * f v) := hf.mul_right _
  have h₂ : Function.HasFiniteSupport
      (fun w : Place (G n) => w.weight * f (w.comap (j n))) :=
    (Place.hasFiniteSupport_comap _ hf).mul_right _
  rw [tsum_eq_finsum h₁, tsum_eq_finsum h₂, Place.weighted_comap _ hf]

variable (A : Layer u H (weight (F := F))) (B : Layer u H (weight (F := G)))

/-- 同じ非負の局所量を二つの規格化で極限に運ぶと、
上の測度の押し出しは下の測度に等しい。 -/
theorem push {d : Site F → ℝ}
    (hf : ∀ n, Function.HasFiniteSupport (fun v => d ⟨n,v⟩)) (hd : ∀ z, 0 ≤ d z)
    {g : Fibre u F → ℝ} {h : Fibre u G → ℝ}
    (hg : Limits (fun z => d z / A.s z) g)
    (hh : Limits (fun z => d (below j z) / B.s z) h) :
    (B.μ.withDensity (fun w => ENNReal.ofReal (h w))).map (projection j u) =
      A.μ.withDensity (fun v => ENNReal.ofReal (g v)) := by
  let a : C(Fibre u F,ℝ) := ⟨g, A.continuous_of_limits hg⟩
  let b : C(Fibre u G,ℝ) := ⟨h, B.continuous_of_limits hh⟩
  have hn (v) : 0 ≤ g v := ge_of_tendsto' (hg v) fun z => div_nonneg (hd _) (A.pos z).le
  have hp (w) : 0 ≤ h w := ge_of_tendsto' (hh w) fun z => div_nonneg (hd _) (B.pos z).le
  let ν := B.μ.withDensity (fun w => ENNReal.ofReal (h w))
  have h₁ := A.finite
  have h₂ := B.finite
  have h₃ := A.regular
  have h₄ := B.regular
  have hl : ν ≤ ENNReal.ofReal ‖b‖ • B.μ := by
    rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun v => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (b.norm_coe_le_norm v)))
  have := Measure.Regular.smul (μ := B.μ) (ENNReal.ofReal_ne_top (r := ‖b‖))
  have hν := regular_of_le hl
  have hnν := isFiniteMeasure_of_le _ hl
  have : (ν.map (projection j u)).InnerRegular :=
    Measure.InnerRegular.map_of_continuous (projection j u).continuous
  change ν.map (projection j u) = _
  apply density_ext (g := a) hn
  intro f k hk
  rw [integral_map (projection j u).continuous.measurable.aemeasurable
    k.continuous.aestronglyMeasurable]
  unfold ν
  have hm : Measurable (fun w => ENNReal.ofReal (h w)) :=
    b.continuous.measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  have hk' : Limits (f ∘ below j) (k.comp (projection j u)) :=
    fun v => (hk (projection j u v)).comp (projects j v)
  refine tendsto_nhds_unique
    (B.weighted_limit (g := b) (B.automatic fun v => ⟨_,hh v⟩) hh hk')
    ((A.weighted_limit (g := a) (A.automatic fun v => ⟨_,hg v⟩) hg hk).congr fun n => ?_)
  exact congrArg (· / H n) (weighted j n _ ((hf n).mul_left fun v => f ⟨n,v⟩)).symm

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

theorem le_degree (i : K →+* L) (w : Place L) :
    index i w ≤ finrank ℚ L := by
  cases w with
  | inf _ => exact finrank_pos
  | fin v =>
    have h : v.e = (v.comap i).e * v.relE i := FinPlace.e_eq rfl
    exact (le_trans ((Nat.le_mul_of_pos_left _ (v.comap i).e_pos).trans_eq h.symm)
      ((Nat.le_mul_of_pos_right v.e v.f_pos).trans v.place.deg_le_finrank))

/-- 有界次数では相対分岐指数も局所定数関数になる。 -/
theorem indices (u : Ultrafilter ι) (hd : ∀ n, finrank ℚ (G n) ≤ r) :
    ∃ e : C(Fibre u G,ℕ), (∀ w, 1 ≤ e w ∧ e w ≤ r) ∧
      ∀ w : Fibre u G, ∀ᶠ z in (w.val : Filter (Site G)), index (j z.1) z.2 = e w := by
  let f (z : Site G) : Fin (r+1) :=
    ⟨index (j z.1) z.2,Nat.lt_succ_of_le ((le_degree _ _).trans (hd z.1))⟩
  let g (w : Fibre u G) := Ultrafilter.extend f w.val
  have hc : Continuous g := (continuous_ultrafilter_extend f).comp continuous_subtype_val
  have h (w : Fibre u G) : ∀ᶠ z in (w.val : Filter (Site G)), f z = g w := by
    have ht : Tendsto f w.val (𝓝 (g w)) := ultrafilter_extend_eq_iff.mp rfl
    exact ht.eventually (show ∀ᶠ x in 𝓝 (g w), x = g w by rw [nhds_discrete]; exact rfl)
  refine ⟨⟨fun w => (g w).val,(continuous_of_discreteTopology (f := Fin.val)).comp hc⟩,?_,
    fun w => (h w).mono fun z hz => congrArg Fin.val hz⟩
  intro w
  obtain ⟨z,hz⟩ := (h w).exists
  change 1 ≤ (g w).val ∧ (g w).val ≤ r
  rw [← hz]
  exact ⟨index_pos _ _,(le_degree _ _).trans (hd z.1)⟩

variable {E E' : Type} [Field E] [Field E'] [Countable E] [Countable E']
  {φ : E →+* Ultrafield u F} {ψ : E' →+* Ultrafield u G}
  (X : System u H φ) (Y : System u H ψ)

/-- どの Borel 集合でも成り立つ分岐補正つきの押し出し公式。
上下の規格化に関係は仮定しない。 -/
theorem push_cutoff {c : Site F → ℝ} (hf : ∀ n, Function.HasFiniteSupport (fun v => c ⟨n,v⟩))
    {g : Fibre u F → ℝ} {h : Fibre u G → ℝ}
    (hg : Test X.asLimit c g) (hh : Test Y.asLimit (c ∘ below j) h)
    {e : C(Fibre u G,ℕ)}
    (he : ∀ w : Fibre u G, ∀ᶠ z in (w.val : Filter (Site G)), index (j z.1) z.2 = e w) :
    (Y.D.μ.withDensity (fun w =>
      ENNReal.ofReal (e w * cutoff (h w) (gap Y.asLimit w)))).map (projection j u) =
    X.D.μ.withDensity (fun v => ENNReal.ofReal (cutoff (g v) (gap X.asLimit v))) := by
  refine push j X.D Y.D (d := fun z => once z.2 (c z)) (fun n => (hf n).subset fun v hv he =>
    hv (by simp [once, show c ⟨n,v⟩ = 0 from he])) ?_
    hg.truncated.lim ?_
  · intro z
    unfold once
    split
    · exact step_nonneg _
    · exact le_rfl
  · intro w
    refine ((hh.truncated.lim w).const_mul (e w : ℝ)).congr' ?_
    filter_upwards [he w] with z hz
    change (e w : ℝ) * (once z.2 (c (below j z)) / Y.D.s z) =
      once (z.2.comap (j z.1)) (c (below j z)) / Y.D.s z
    rw [← hz, ← mul_div_assoc]
    unfold once
    rw [step_map]
    split <;> simp

variable {I J : Type} [Fintype I] [Fintype J] {x : I → E} {y : J → E}

def locus (x : I → E) (y : J → E) (v : Fibre u F) : ℝ :=
  cutoff (logMax (X.abs v) x - logMax (X.abs v) y) (gap X.asLimit v)

/-- 同じ有限個の切断を両体で評価する場合。まず上の体の完備剰余体の値群で
切断し、その後に相対分岐指数を掛ける。 -/
theorem project_sections (hd : ∀ n, finrank ℚ (G n) ≤ r) (σ : E →+* E')
    (hs : ∀ x, ψ (σ x) = Ultrafield.map j (φ x)) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e : C(Fibre u G,ℕ), (∀ w, 1 ≤ e w ∧ e w ≤ r) ∧
      (∀ w : Fibre u G, ∀ᶠ z in (w.val : Filter (Site G)), index (j z.1) z.2 = e w) ∧
      (Y.D.μ.withDensity (fun w => ENNReal.ofReal (e w * locus Y (σ ∘ x) (σ ∘ y) w))).map
        (projection j u) =
        X.D.μ.withDensity (fun v => ENNReal.ofReal (locus X x y v)) := by
  obtain ⟨e,he,ht⟩ := indices j u hd
  let a := fun (n : ι) i => (φ (x i)).rep n
  let b := fun (n : ι) i => (φ (y i)).rep n
  let c (z : Site F) := contact (a z.1) (b z.1) z.2
  refine ⟨e,he,ht,push_cutoff j X Y (c := c)
    (g := fun v => logMax (X.abs v) x - logMax (X.abs v) y)
    (h := fun w => logMax (Y.abs w) (σ ∘ x) - logMax (Y.abs w) (σ ∘ y))
    (fun n => finite_contact (a n) (b n))
    ((logMaxTest X.asLimit hx (fun i => Ultrafield.mk_rep (φ (x i)))).sub
      (logMaxTest X.asLimit hy (fun i => Ultrafield.mk_rep (φ (y i))))) ?_ ht⟩
  have e' : c ∘ below j = fun z : Site G =>
      logMax z.2.abv (j z.1 ∘ a z.1) - logMax z.2.abv (j z.1 ∘ b z.1) := by
    funext z
    rw [log_max, log_max]
    rfl
  have h (z : E) : Ultrafield.mk (fun n => j n ((φ z).rep n)) = ψ (σ z) := by
    rw [hs, ← Ultrafield.map_mk, Ultrafield.mk_rep]
  have ne {D : Type} (f : D → E) (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩
  rw [e']
  exact (logMaxTest Y.asLimit (ne x hx) (fun i => h (x i))).sub
    (logMaxTest Y.asLimit (ne y hy) (fun i => h (y i)))

/-- 判別式の差だけが収束すればよい。各項の次数を有界とは仮定しない。 -/
theorem count_limit (σ : E →+* E') (hs : ∀ x, ψ (σ x) = Ultrafield.map j (φ x))
    (hx : x ≠ 0) (hy : y ≠ 0) {d : ℝ}
    (hd : Tendsto (fun n => (disc (G n) - disc (F n)) / H n) u (𝓝 d)) :
    0 ≤ LinearSystem.count X x y - LinearSystem.count Y (σ ∘ x) (σ ∘ y) ∧
      LinearSystem.count X x y - LinearSystem.count Y (σ ∘ x) (σ ∘ y) ≤ d := by
  let a := fun (n : ι) i => (φ (x i)).rep n
  let b := fun (n : ι) i => (φ (y i)).rep n
  have h (z : E) : Ultrafield.mk (fun n => j n ((φ z).rep n)) = ψ (σ z) := by
    rw [hs, ← Ultrafield.map_mk, Ultrafield.mk_rep]
  have ne {D : Type} (f : D → E) (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact Function.ne_iff.mpr ⟨i,(map_ne_zero σ).mpr hi⟩
  have h₁ := LinearSystem.count_lim X hx hy
    (fun i => Ultrafield.mk_rep (φ (x i))) (fun i => Ultrafield.mk_rep (φ (y i)))
  have h₂ := LinearSystem.count_lim Y (ne x hx) (ne y hy) (fun i => h (x i)) (fun i => h (y i))
  have hb (n) : 0 ≤ count (contact (a n) (b n)) -
      count (contact (j n ∘ a n) (j n ∘ b n)) ∧
      count (contact (a n) (b n)) - count (contact (j n ∘ a n) (j n ∘ b n)) ≤
      disc (G n) - disc (F n) :=
    ⟨(count_contact (j n) (a n) (b n)).1, by linarith only [count_plus_disc (j n) (a n) (b n)]⟩
  refine ⟨ge_of_tendsto (h₁.sub h₂) ?_, le_of_tendsto_of_tendsto (h₁.sub h₂) hd ?_⟩
  · filter_upwards [X.growth.eventually (eventually_ge_atTop 0)] with n hn
    rw [← sub_div]
    exact div_nonneg (hb n).1 hn
  · filter_upwards [X.growth.eventually (eventually_ge_atTop 0)] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (hb n).2 hn

/-- 固定数体の添加では、拡大次数が動く場合にも切断計数の極限は同じ。 -/
theorem fixed_limit (M : Type) [Field M] [NumberField M]
    [∀ n, Algebra (F n) (G n)] [∀ n, Algebra M (G n)]
    (hM : ∀ n, Algebra.adjoin (F n) (Set.range (algebraMap M (G n))) = ⊤)
    (σ : E →+* E')
    (hs : ∀ x, ψ (σ x) = Ultrafield.map (fun n => algebraMap (F n) (G n)) (φ x))
    (hx : x ≠ 0) (hy : y ≠ 0) :
    LinearSystem.count X x y = LinearSystem.count Y (σ ∘ x) (σ ∘ y) := by
  obtain ⟨C,hC⟩ := fixed_compositum M
  let ι' n := algebraMap (F n) (G n)
  have hd : Tendsto (fun n => (disc (G n) - disc (F n)) / H n) u (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C)).div_atTop X.growth) ?_ ?_
    · filter_upwards [X.growth.eventually (eventually_ge_atTop 0)] with n hn
      have h := relative_bounds (ι' n) (f := 0) (by simp [Function.HasFiniteSupport])
      exact div_nonneg (h.1.trans h.2) hn
    · filter_upwards [X.growth.eventually (eventually_ge_atTop 0)] with n hn
      exact div_le_div_of_nonneg_right (hC (F n) (G n) (hM n)).1 hn
  have h := count_limit ι' X Y σ hs hx hy hd
  exact sub_eq_zero.mp (h.2.antisymm h.1)

end VojtaGVF.Tower
