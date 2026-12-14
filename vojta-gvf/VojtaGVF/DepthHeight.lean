module

public import VojtaGVF.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
§12.1. Recovering S from heights and the smallest integral values.
The product formula applied to the full row separates off the one
infinite place. Moving coefficients contribute o(H).
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
namespace VojtaGVF.Marked
open Sequences Adelic Distribution

section Arch

def infinity : AbsoluteValue ℚ ℝ := (Place.inf default).abv

lemma infinity_eq (x : ℚ) : infinity x = |(x : ℝ)| := by
  change (default : NumberField.InfinitePlace ℚ) x = _
  simp

lemma infinity_int (x : ℤ) : infinity x = ‖x‖ := by
  rw [infinity_eq,Rat.cast_intCast,← Real.norm_eq_abs,Int.norm_cast_real]

lemma infinity_nat (x : ℕ) : infinity x = x := by
  rw [infinity_eq,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]

lemma primitive_height (c : ℚ × ℚ) :
    max (infinity (primitive c).1) (infinity (primitive c).2) = Real.exp (height (c.1 / c.2)) := by
  by_cases h : c.2 = 0
  · simp [primitive,h]
  simp only [primitive,ite_eq_right h,Int.cast_natCast,infinity_int,infinity_nat,Relations.exp_height]

/-- Exact formula at the unique infinite place of ℚ. -/
theorem arch_contact {c : ℚ × ℚ} {x : ℚ} (hx : x ≠ 0) (hf : form c x ≠ 0) :
    contact infinity c x = height x - Real.log ‖integerValue c x‖ + height (c.1 / c.2) := by
  have hc : c ≠ 0 := by rintro rfl; simp [form] at hf
  obtain ⟨t,ht,he,ef⟩ := evaluate_primitive hc (x := x)
  have em : logMax infinity ((algebraMap ℚ ℚ) ∘ coeff c) =
      Real.log (infinity t) + height (c.1 / c.2) := by
    have ev : Projective.normMax infinity (coeff c) =
        infinity t * Real.exp (height (c.1 / c.2)) := by
      rw [norm_coeff,← primitive_height c]
      conv_lhs => rw [he]
      simp only [map_mul,← mul_max_of_nonneg _ _ (infinity.nonneg _)]
    simp only [Function.comp_def,Algebra.algebraMap_self_apply]
    change Real.log (Projective.normMax _ _) = _
    rw [ev, Real.log_mul (infinity.pos ht).ne' (Real.exp_pos _).ne',Real.log_exp]
  have es : max 1 (infinity x) * infinity x.den = Real.exp (height x) := by
    rw [max_mul_of_nonneg _ _ (infinity.nonneg _),one_mul,← map_mul,x.mul_den_eq_num,max_comm,
      infinity_int,infinity_nat,Relations.exp_height]
  have hd : infinity x.den ≠ 0 := (infinity.pos (Nat.cast_ne_zero.mpr x.den_nz)).ne'
  have hn : (integerValue c x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (integerValue_ne hf)
  have eq := Real.log_mul (show 0 < max 1 (infinity x) from one_pos.trans_le (le_max_left ..)).ne' hd
  rw [es,Real.log_exp,log_size hx] at eq
  rw [contact,em,ef,map_div₀,map_mul,Real.log_div
    (mul_ne_zero (infinity.pos ht).ne' (infinity.pos hn).ne') hd,
    Real.log_mul (infinity.pos ht).ne' (infinity.pos hn).ne',infinity_int]
  linarith only [eq]

end Arch

variable {ι I E : Type} {J : I → Type} [∀ i, Fintype (J i)] [Field E]
  {m : Marks ℚ J} {x : I → ℚ}

/-- The minimum log absolute value of a primitive linear form in one row. -/
def least (m : Marks ℚ J) (x : I → ℚ) (i : I) :=
  -largest (fun j => -Real.log ‖integerValue (m i j) (x i)‖)

lemma least_spec (m : Marks ℚ J) (x : I → ℚ) (i : I) :
    (∃ j, least m x i = Real.log ‖integerValue (m i j) (x i)‖) ∧
    ∀ j, least m x i ≤ Real.log ‖integerValue (m i j) (x i)‖ := by
  unfold least
  constructor
  · obtain ⟨j,hj⟩ := largest_eq fun j => -Real.log ‖integerValue (m i j) (x i)‖
    exact ⟨j,by rw [hj,neg_neg]⟩
  exact fun j => neg_le.mp (le_largest (fun j => -Real.log ‖integerValue (m i j) (x i)‖) j)

lemma arch_error (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (i : I) :
    0 ≤ rowContact infinity m x i - (height (x i) - least m x i) ∧
    rowContact infinity m x i - (height (x i) - least m x i) ≤
      largest (fun j => height ((m i j).1 / (m i j).2)) := by
  obtain ⟨⟨j,hj⟩,hl⟩ := least_spec m x i
  refine ⟨sub_nonneg.mpr ?_,sub_le_iff_le_add.mpr ?_⟩
  · apply le_trans _ (le_largest (fun k => contact infinity (m i k) (x i)) j)
    rw [arch_contact (hx i) (hr i j),hj]
    exact le_add_of_nonneg_right (height_nonneg _)
  apply largest_le
  intro k
  rw [arch_contact (hx i) (hr i k),add_comm]
  exact add_le_add (le_largest (fun j => height ((m i j).1 / (m i j).2)) k) (sub_le_sub_left (hl k) _)

lemma row_split [Fintype I] [Nonempty I] (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (i : I) :
    (∑ᶠ w : Place ℚ, w.weight * rowContact w.abv m x i) =
      (∑ᶠ p, massAt m x p i) + rowContact infinity m x i := by
  let arch := (Place.inf default : Place ℚ)
  let f (w : Place ℚ) := if w = arch then rowContact infinity m x i else 0
  have he : (fun w : Place ℚ => w.weight * rowContact w.abv m x i) =
      fun w => w.weight * rowValue m x i w + f w := by
    funext w
    rcases w with w|w
    · rw [Subsingleton.elim w default]
      simp [f,arch,rowValue,step,infinity]
    simp [f,arch,rowValue,step_fin_pos]
  have hf : Function.HasFiniteSupport f :=
    (Set.finite_singleton arch).subset fun w hw => by
      exact by_contra fun hn => hw (ite_eq_right hn)
  have hfinite : Function.HasFiniteSupport (fun w : Place ℚ => w.weight * rowValue m x i w) :=
    (row_finite hr hx i).mul_right _
  rw [he,finsum_add_distrib hfinite hf,row_mean hr hx,
    finsum_eq_single f arch (fun w hw => ite_eq_right hw)]
  simp [f]

/-- Away from the small coefficient field, at most one mark has
nonzero contact. This includes all ties for the maximum. -/
theorem row_sum {M B : Type} [Field M] [Algebra M E] [Fintype B] [Nonempty B]
    {w : AbsoluteValue E ℝ} (hu : IsNonarchimedean w) (hw : Trivial w M)
    {m : B → M × M} (hm : ∀ j k, j ≠ k → delta (m j) (m k) ≠ 0)
    {x : E} (hx : x ≠ 0) (hr : ∀ j, form (m j) x ≠ 0) :
    largest (fun j => contact w (m j) x) =
      (Fintype.card B : ℝ) * size w x - ∑ j, Real.log (w (form (m j) x)) := by
  let f (j : B) := w (form (m j) x)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have he : largest (fun k => contact w (m k) x) = contact w (m j) x := by
    refine le_antisymm (largest_le fun k => ?_) (le_largest (fun k => contact w (m k) x) j)
    rw [contact_eq hw,contact_eq hw]
    exact sub_le_sub_left (Real.log_le_log (w.pos (hr j)) (hj k (Finset.mem_univ k))) _
  have hs : ∑ k, (size w x - Real.log (f k)) = size w x - Real.log (f j) := by
    refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_
    intro k hk hne
    have h : max (f j) (f k) = max 1 (w x) := max_pair hu hw (hm j k hne.symm) x
    rw [max_eq_right (hj k hk)] at h
    rw [h,log_size hx,sub_self]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  rw [he,contact_eq hw]
  exact hs.symm

variable {u : Ultrafilter ι} {H : ι → ℝ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}
  {φ : E →+* Q u} (A : System u H φ) {q : Marks E J} {y : I → E}

def markSize (m : Marks ℚ J) (i : I) := largest (fun j => height ((m i j).1 / (m i j).2))

lemma markSize_negligible (hh : Tendsto H u atTop)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (i : I) :
    Tendsto (fun n => markSize (P n) i / H n) u (𝓝 0) := by
  let c (j : Option (J i)) (n : ι) := (P n i j).1 / (P n i j).2
  have hc (j) : Tiny u H (c j) := by
    apply (mk_mem_small (hh := hh)).mp
    change Ultrafield.mk ((fun n => coeff (P n i j) true) / (fun n => coeff (P n i j) false)) ∈ k hh
    rw [div_eq_mul_inv,map_mul,Ultrafield.mk_inv,← div_eq_mul_inv]
    exact (k hh).div_mem (mk_mem_small.mpr (ht i j true)) (mk_mem_small.mpr (ht i j false))
  have hm : Tendsto (fun n => largest fun j => height (c j n) / H n) u (𝓝 0) := by
    have hb : largest (fun _ : Option (J i) => (0:ℝ)) = 0 := (largest_eq _).choose_spec
    rw [← hb]
    exact largest_lim (c := fun j n => height (c j n) / H n) hc
  refine hm.congr' ?_
  filter_upwards [hh.eventually (eventually_ge_atTop 0)] with n hn
  exact (largest_div _ hn).symm

lemma arch_negligible (hh : Tendsto H u atTop) (hr : ∀ᶠ n in u, Regular (P n) (X n))
    (hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0) (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (i : I) : Tendsto (fun n =>
      (rowContact infinity (P n) (X n) i - (height (X n i) - least (P n) (X n) i)) / H n) u (𝓝 0) := by
  have hm := markSize_negligible hh ht i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [hr,hn,hh.eventually (eventually_ge_atTop 0)] with n h h' hH
    exact div_nonneg (arch_error h h' i).1 hH
  filter_upwards [hr,hn,hh.eventually (eventually_ge_atTop 0)] with n h h' hH
  exact div_le_div_of_nonneg_right (arch_error h h' i).2 hH

/-- Evaluate the integral of the full row by the product formula.
Only the coefficients need to lie in the small field. -/
theorem total_row [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n))
    (hn : ∀ i, y i ≠ 0) (i : I) :
    (∫ v, rowContact (A.abs v) q y i ∂A.D.μ) =
      (Fintype.card (Option (J i)) : ℝ) * ∫ v, size (A.abs v) (y i) ∂A.D.μ := by
  let M := (k A.growth).comap φ
  have hs : ∀ᵐ v ∂A.D.μ, Trivial (A.abs v) M :=
    trivial_ae A.asLimit (M := M) fun a => a.2
  let a (i) (j) (b) : M := ⟨coeff (q i j) b, by
    change φ (algebraMap E E (coeff (q i j) b)) ∈ k A.growth
    rw [← hp i j b]
    exact mk_mem_small.mpr (ht i j b)⟩
  let m : Marks M J := fun i j => (a i j true,a i j false)
  have hp' : Represents φ m P := fun i j b => by cases b <;> exact hp i j _
  let f (v : RatFibre u) := size (A.abs v) (y i)
  let g (j : Option (J i)) (v : RatFibre u) := Real.log (A.abs v (form (q i j) (y i)))
  let d : ℝ := Fintype.card (Option (J i))
  have he : (fun v => rowContact (A.abs v) q y i) =ᵐ[A.D.μ]
      fun v => d * f v - ∑ j, g j v := by
    filter_upwards [hs] with v hv
    have hc (j) : contact (A.abs v) (q i j) (y i) = contact (A.abs v) (m i j) (y i) := by
      have e : algebraMap E E ∘ coeff (q i j) = algebraMap M E ∘ coeff (m i j) :=
        funext fun b => by cases b <;> rfl
      rw [contact,contact,e]
      rfl
    have hr' : ∀ j, form (m i j) (y i) ≠ 0 := fun j => hr i j
    simp only [rowContact,hc]
    exact row_sum (A.nonarch v) hv (m := m i) (hp'.separated hm i) (hn i) hr'
  have hf : Integrable f A.D.μ :=
    (Joint.numberHeight A.asLimit (Ultrafield.mk_rep (φ (y i)))).1
  have hg (j) : Integrable (g j) A.D.μ := A.asLimit.G.integrable (form (q i j) (y i))
  rw [integral_congr_ae he,integral_sub (hf.const_mul d)
    (integrable_finsetSum _ fun j _ => hg j),integral_const_mul,integral_finsetSum _ (fun j _ => hg j)]
  have hz (j) : (∫ v, g j v ∂A.D.μ) = 0 := A.asLimit.G.prod_eq (form (q i j) (y i))
  simp only [hz,Finset.sum_const_zero,sub_zero]
  rfl

variable [Fintype I] [Nonempty I]

include A in
/-- The loss due to retaining only the largest order on each row is
asymptotically invisible. The correction at infinity is the actual minimum. -/
theorem depth_height [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, values u X i = φ (y i)) (hne : ∀ i, values u X i ≠ 0)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n))
    (i : I) :
    Tendsto (fun n => ((∑ᶠ p, massAt (P n) (X n) p i) -
        ((Fintype.card (J i) : ℝ) * height (X n i) + least (P n) (X n) i)) / H n) u (𝓝 0) := by
  have hs := regular_stages hr hp hx
  have hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp (hne i)
  have ha := arch_negligible A.growth hs hn ht i
  have hy (j) : y j ≠ 0 := fun h => hne j (by rw [hx j,h,map_zero])
  let a := ∫ v, size (A.abs v) (y i) ∂A.D.μ
  have hv : Tendsto (fun n => height (X n i) / H n) u (𝓝 a) :=
    (Joint.numberHeight A.asLimit (x := y i) (X := fun n => X n i) (hx i)).2
  have hl : Tendsto (fun n => (∑ᶠ w : Place ℚ,
      w.weight * rowContact w.abv (P n) (X n) i) / H n) u
      (𝓝 (∫ v, rowContact (A.abs v) q y i ∂A.D.μ)) := (row_test A hr hp hx i).integral.2
  rw [total_row A hr hp ht hm hy] at hl
  have h := (hl.sub (hv.const_mul (Fintype.card (Option (J i)) : ℝ))).sub ha
  dsimp only [a] at h
  rw [sub_self,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hs,hn] with n h h'
  rw [row_split h h',Fintype.card_option,Nat.cast_add,Nat.cast_one]
  ring

/-- S = ∑ᵢ ((dᵢ−1)hᵢ + lᵢ) + o(H) for separated moving marks.
The number dᵢ of marks includes the distinguished mark. -/
theorem balance (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n))
    (hr : ∀ᶠ n in u, Regular (P n) (X n)) (hne : ∀ i, values u X i ≠ 0) :
    Tendsto (fun n => (sumDepth (P n) (X n) -
      ∑ i, ((Fintype.card (J i) : ℝ) * height (X n i) + least (P n) (X n) i)) / H n) u (𝓝 0) := by
  obtain ⟨E,_,_,φ,A,q,y,hp,hx⟩ := realize_marks hh hb ht
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    depth_height A (regular_lift hr hp hx) hp hx hne ht hm i
  simpa only [sumDepth,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const_zero] using h

/-- The limit of the difference in (excess) is exactly the deficit
in the joint counting inequality. No row-by-row truncation occurs. -/
theorem deficit_limit (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (ht : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b)) (hm : ∀ᶠ n in u, Separated (P n))
    (hr : ∀ᶠ n in u, Regular (P n) (X n)) (hne : ∀ i, values u X i ≠ 0)
    {h : I → ℝ} {r : ℝ} (hi : ∀ i, Tendsto (fun n => height (X n i) / H n) u (𝓝 (h i)))
    (hr' : Tendsto (fun n => radical (P n) (X n) / H n) u (𝓝 r)) :
    Tendsto (fun n => (sumDepth (P n) (X n) - radical (P n) (X n) -
      ∑ i, (height (X n i) + least (P n) (X n) i)) / H n) u (𝓝 (weighted J h - r)) := by
  have hw := tendsto_finsetSum Finset.univ fun i _ =>
    (hi i).const_mul ((Fintype.card (J i) : ℝ) - 1)
  have he := (balance hh hb ht hm hr hne).add (hw.sub hr')
  rw [zero_add] at he
  refine he.congr fun n => ?_
  simp only [← mul_div_assoc,← Finset.sum_div,← sub_div,← add_div,sub_mul,one_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  ring

/-- Passing from a strict limit gap to an ordinary positive rational margin. -/
theorem rational_margin {a b : ι → ℝ} {d : ℝ} (hh : Tendsto H u atTop) (hd : 0 < d)
    (h : Tendsto (fun n => (a n - b n) / H n) u (𝓝 d)) :
    ∃ c : ℚ, 0 < c ∧ ∀ᶠ n in u, b n + c * H n ≤ a n := by
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hd
  refine ⟨c,by exact_mod_cast hc,?_⟩
  filter_upwards [hh.eventually (eventually_gt_atTop 0),h.eventually (lt_mem_nhds hc')] with n hn h'
  rw [add_comm]
  exact le_sub_iff_add_le.mp ((lt_div_iff₀ hn).mp h').le

end VojtaGVF.Marked
