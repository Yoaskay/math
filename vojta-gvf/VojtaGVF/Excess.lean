module

public import VojtaGVF.Primes
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
§12.1. The excess of multiplicities on the common spectral fibre.
The multiplicities are orders of actual integer values of primitive
linear forms. We subtract just one density for the union of contacts.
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

section Integer

/-- Coefficients of a primitive integral representative of a nonzero
linear form, also allowing the mark at infinity. -/
def primitive (c : ℚ × ℚ) : ℤ × ℤ :=
  if c.2 = 0 then (1,0) else ((c.1/c.2).num,(c.1/c.2).den)

lemma primitive_spec {c : ℚ × ℚ} (h : c ≠ 0) :
    IsCoprime (primitive c).1 (primitive c).2 ∧
    ∃ t : ℚ, t ≠ 0 ∧ c = (t*(primitive c).1,t*(primitive c).2) := by
  rcases c with ⟨a,b⟩
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := fun h' => h (by rw [h']; rfl)
    simpa [primitive,isCoprime_one_left] using (show ∃ t : ℚ, t ≠ 0 ∧ a = t from ⟨a,ha,rfl⟩)
  let z := a/b
  have hd : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  simp only [primitive,hb,ite_false,Int.cast_natCast]
  refine ⟨z.isCoprime_num_den,b / z.den,div_ne_zero hb hd,Prod.ext ?_ ?_⟩
  · change a = b / (z.den:ℚ) * z.num
    rw [div_mul_eq_mul_div,mul_div_assoc,z.num_div_den]
    exact (mul_div_cancel₀ _ hb).symm
  exact (div_mul_cancel₀ _ hd).symm

def integerValue (c : ℚ × ℚ) (x : ℚ) : ℤ :=
  (primitive c).1 * x.num + (primitive c).2 * x.den

def depth (p : Nat.Primes) (c : ℚ × ℚ) (x : ℚ) : ℕ :=
  (integerValue c x).natAbs.factorization p

lemma vp_integer (p : Nat.Primes) (n : ℤ) (hn : n ≠ 0) :
    -Real.log (vp p n) = (n.natAbs.factorization p.val : ℝ) * Real.log p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : vp p n = vp p (n.natAbs : ℚ) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs]
    rcases le_total 0 n with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,Int.cast_neg,(vp p).map_neg]
  let w : PPlace ℚ p.val := ⟨primeEquiv.symm p,congrArg Subtype.val (primeEquiv.apply_symm_apply p)⟩
  have hv := w.abv_ratCast (n.natAbs : ℚ)
  rw [Rat.cast_natCast,Rat.cast_natCast,Padic.norm_eq_zpow_neg_valuation
    (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)),Padic.valuation_natCast,
    zpow_neg,zpow_natCast] at hv
  change vp p n.natAbs = _ at hv
  rw [he,hv,Real.log_inv,neg_neg,Real.log_pow,Nat.factorization_def _ p.property]

lemma evaluate_primitive {c : ℚ × ℚ} {x : ℚ} (hc : c ≠ 0) :
    ∃ t : ℚ, t ≠ 0 ∧ c = (t*(primitive c).1,t*(primitive c).2) ∧
      form c x = t * integerValue c x / x.den := by
  obtain ⟨_,t,ht,he⟩ := primitive_spec hc
  refine ⟨t,ht,he,?_⟩
  have hd : (x.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have ha : c.1 = t*(primitive c).1 := congrArg Prod.fst he
  have hb : c.2 = t*(primitive c).2 := congrArg Prod.snd he
  simp only [form,integerValue,ha,hb,Algebra.algebraMap_self_apply,Int.cast_add,
    Int.cast_mul,Int.cast_natCast]
  rw [eq_div_iff hd,add_mul,mul_assoc,x.mul_den_eq_num]
  ring

lemma integerValue_ne {c : ℚ × ℚ} {x : ℚ} (hf : form c x ≠ 0) :
    integerValue c x ≠ 0 := by
  have hc : c ≠ 0 := by rintro rfl; simp [form] at hf
  obtain ⟨_,_,_,e⟩ := evaluate_primitive (x := x) hc
  exact fun h => hf (by rw [e,h,Int.cast_zero,mul_zero,zero_div])

lemma norm_coeff (w : AbsoluteValue ℚ ℝ) (c : ℚ × ℚ) :
    Projective.normMax w (coeff c) = max (w c.1) (w c.2) := by
  apply le_antisymm
  · apply ciSup_le
    rintro (_|_)
    · exact le_max_right ..
    · exact le_max_left ..
  · apply max_le
    · exact le_ciSup (Set.finite_range (fun i => w (coeff c i))).bddAbove true
    · exact le_ciSup (Set.finite_range (fun i => w (coeff c i))).bddAbove false

/-- The maximum depth on one row uses ordinary p-adic orders. -/
theorem contact_depth (p : Nat.Primes) {c : ℚ × ℚ} {x : ℚ} (hx : x ≠ 0)
    (hf : form c x ≠ 0) :
    contact (vp p) c x = (depth p c x : ℝ) * Real.log p.val := by
  have hc : c ≠ 0 := by rintro rfl; simp [form] at hf
  obtain ⟨t,ht,he,ef⟩ := evaluate_primitive (x := x) hc
  have hd : (x.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have em : Projective.normMax (vp p) (coeff c) = vp p t := by
    rw [norm_coeff,he]
    simp only [map_mul,← mul_max_of_nonneg _ _ ((vp p).nonneg _),
      vp_primitive p (primitive_spec hc).1,mul_one]
  have es : max 1 (vp p x) * (vp p x.den) = 1 := by
    rw [max_mul_of_nonneg _ _ ((vp p).nonneg _),one_mul,← map_mul,x.mul_den_eq_num,max_comm]
    simpa only [Int.cast_natCast] using vp_primitive p x.isCoprime_num_den
  have hn : (integerValue c x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (integerValue_ne hf)
  have he' : logMax (vp p) (algebraMap ℚ ℚ ∘ coeff c) = Real.log (vp p t) := by
    simp only [logMax,Function.comp_def,Algebra.algebraMap_self_apply]
    exact congrArg _ em
  have hp := ((vp p).pos hd).ne'
  have hs : 0 < max 1 (vp p x) := one_pos.trans_le (le_max_left ..)
  have eq := Real.log_mul hs.ne' hp
  rw [es,Real.log_one] at eq
  rw [contact,he',← log_size hx,ef,map_div₀,map_mul,Real.log_div
    (mul_ne_zero ((vp p).pos ht).ne' ((vp p).pos hn).ne') hp,
    Real.log_mul ((vp p).pos ht).ne' ((vp p).pos hn).ne',depth,
    ← vp_integer p _ (integerValue_ne hf)]
  linarith only [eq]

end Integer

variable {ι I E : Type} {J : I → Type} [∀ i, Fintype (J i)] [Field E]

/-- The largest order among the marks on the i-th line. -/
def order (m : Marks ℚ J) (x : I → ℚ) (p : Nat.Primes) (i : I) : ℕ :=
  Finset.univ.sup fun j => depth p (m i j) (x i)

def rowContact (w : AbsoluteValue E ℝ) (m : Marks E J) (x : I → E) (i : I) : ℝ :=
  largest fun j => contact w (m i j) (x i)

variable {m : Marks ℚ J} {x : I → ℚ}

lemma chosen (m : Marks ℚ J) (x : I → ℚ) (p : Nat.Primes) (i : I) :
    ∃ j, order m x p i = depth p (m i j) (x i) := by
  obtain ⟨j,_,e⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty
    (fun j => depth p (m i j) (x i))
  exact ⟨j,e⟩

lemma row_depth (p : Nat.Primes) (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (i : I) :
    rowContact (vp p) m x i = (order m x p i : ℝ) * Real.log p.val := by
  have h0 := Real.log_nonneg (show (1:ℝ) ≤ p.val by exact_mod_cast p.property.one_le)
  refine le_antisymm (largest_le fun j => ?_) ?_
  · rw [contact_depth _ (hx i) (hr i j)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.le_sup (f := fun j => depth p (m i j) (x i)) (Finset.mem_univ j))) h0
  obtain ⟨j,e⟩ := chosen m x p i
  rw [e,← contact_depth _ (hx i) (hr i j)]
  exact le_largest (fun k => contact (vp p) (m i k) (x i)) j

variable [Fintype I] [Nonempty I]

theorem hits_order (p : Nat.Primes) (hr : Regular m x) (hx : ∀ i, x i ≠ 0) :
    hits (vp p) m x ↔ ∃ i, 0 < order m x p i := by
  have h0 := Real.log_pos (show (1:ℝ) < p.val by exact_mod_cast p.property.one_lt)
  rw [hits_iff _ hr hx]
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,e⟩ := largest_eq fun a : Σ i, Option (J i) => contact (vp p) (m a.1 a.2) (x a.1)
    have hl : 0 < rowContact (vp p) m x i := h.trans_le (e.le.trans
      (le_largest (fun k => contact (vp p) (m i k) (x i)) j))
    rw [row_depth _ hr hx] at hl
    exact ⟨i,Nat.cast_pos.mp (pos_of_mul_pos_left hl h0.le)⟩
  rintro ⟨i,hi⟩
  have he : rowContact (vp p) m x i ≤ unionLog (vp p) m x :=
    largest_le fun j => le_largest (fun a : Σ i, Option (J i) =>
      contact (vp p) (m a.1 a.2) (x a.1)) ⟨i,j⟩
  rw [row_depth _ hr hx] at he
  exact (mul_pos (Nat.cast_pos.mpr hi) h0).trans_le he

def rowValue (m : Marks ℚ J) (x : I → ℚ) (i : I) (w : Place ℚ) : ℝ :=
  if 0 < step w then rowContact w.abv m x i else 0

def massAt (m : Marks ℚ J) (x : I → ℚ) (p : Nat.Primes) (i : I) :=
  (order m x p i : ℝ) * Real.log p.val

/-- S of §12.1. -/
def sumDepth (m : Marks ℚ J) (x : I → ℚ) :=
  ∑ i, ∑ᶠ p, massAt m x p i

lemma support_depth (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (i : I) :
    Function.support (fun p => massAt m x p i) ⊆ {p : Nat.Primes | hits (vp p) m x} := by
  intro p hp
  exact (hits_order p hr hx).mpr ⟨i,Nat.pos_of_ne_zero fun h => hp (by simp [massAt,h])⟩

theorem sumDepth_eq (hr : Regular m x) (hx : ∀ i, x i ≠ 0) :
    sumDepth m x = ∑ p ∈ (primes_finite hr).toFinset,
      (∑ i, (order m x p i : ℝ)) * Real.log p.val := by
  simp only [sumDepth,Finset.sum_mul]
  rw [Finset.sum_comm (s := (primes_finite hr).toFinset)]
  exact Finset.sum_congr rfl fun i _ => finsum_eq_sum_of_support_subset _ (by
    rw [Set.Finite.coe_toFinset]; exact support_depth hr hx i)

lemma row_finite (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (i : I) :
    Function.HasFiniteSupport (rowValue m x i) := by
  refine (hits_finite hr).subset ?_
  rintro (v|w) h
  · exact (h (ite_eq_right (by simp [step]))).elim
  have hw : vp (primeEquiv w) = (Place.fin w).abv := by simp [vp]
  rw [Set.mem_ofPred_eq,← hw]
  apply support_depth hr hx i
  intro h'
  apply h
  rw [rowValue,ite_eq_left (step_fin_pos _),← hw,row_depth _ hr hx]
  exact h'

lemma row_mean (hr : Regular m x) (hx : ∀ i, x i ≠ 0) (i : I) :
    (∑ᶠ w, w.weight * rowValue m x i w) = ∑ᶠ p, massAt m x p i := by
  have hf : Function.HasFiniteSupport (fun w : Place ℚ => w.weight * rowValue m x i w) :=
    (row_finite hr hx i).mul_right _
  rw [Place.finsum_split hf]
  have h (w : FinPlace ℚ) :
      (Place.fin w).weight * rowValue m x i (.fin w) = massAt m x (primeEquiv w) i := by
    have he := row_depth (primeEquiv w) hr hx i
    simp only [vp,Equiv.symm_apply_apply] at he
    simpa [rowValue,step_fin_pos,massAt] using he
  simp_rw [h]
  rw [finsum_comp_equiv primeEquiv (f := fun p => massAt m x p i)]
  simp [rowValue,step]

variable {u : Ultrafilter ι} {H : ι → ℝ} {P : ι → Marks ℚ J} {X : ι → I → ℚ}
  {φ : E →+* Q u} (A : System u H φ) {q : Marks E J} {y : I → E}

/-- Extend by zero from the clopen part of the fibre coming from
finite places. No power of the limiting value-group step occurs here. -/
def density (A : System u H φ) (q : Marks E J) (y : I → E) (i : I) : RatFibre u → ℝ :=
  (patch u {z : RatSite ι | 0 < step z.2}).indicator (fun v => rowContact (A.abs v) q y i)

omit [Nonempty I] [Fintype I] in
theorem row_test [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, values u X i = φ (y i)) (i : I) :
    Joint.Test A.asLimit
      (fun z => rowContact z.2.abv (P z.1) (X z.1) i)
      (fun v => rowContact (A.abs v) q y i) := by
  have hX (i) : Ultrafield.mk (u := u) (F := fun _ => ℚ) (fun n => X n i) = φ (y i) := hx i
  unfold rowContact
  apply Joint.Test.sup
  intro j
  have hc : (algebraMap E E) ∘ coeff (q i j) ≠ 0 := by
    intro he
    have ha : algebraMap E E (q i j).1 = 0 := congrFun he true
    have hb : algebraMap E E (q i j).2 = 0 := congrFun he false
    exact hr i j (by rw [form,ha,hb,zero_mul,zero_add])
  exact ((Joint.logMaxTest A.asLimit hc (hp i j)).add
    ((Joint.Test.zero A.asLimit).max (Joint.Test.log A.asLimit (hX i)))).sub
      (Joint.Test.log A.asLimit (hp.eval hX i j))

omit [Nonempty I] [Fintype I] in
theorem row_limit [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, values u X i = φ (y i)) (i : I) :
    Limits (fun z : RatSite ι => rowValue (P z.1) (X z.1) i z.2 / A.D.s z)
      (density A q y i) := by
  have ht := row_test A hr hp hx i
  have hl : Limits (fun z : RatSite ι => rowContact z.2.abv (P z.1) (X z.1) i / A.D.s z)
      (fun v => rowContact (A.abs v) q y i) := ht.lim
  have he := hl.indicator {z | 0 < step z.2}
  refine fun v => (he v).congr fun z => ?_
  simp [Set.indicator,rowValue,ite_div]

/-- The multiplicity test has a continuous integrable density, and its
integral is the limit of the actual weighted sum of orders. -/
theorem row_integral [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, values u X i = φ (y i)) (hne : ∀ i, values u X i ≠ 0) (i : I) :
    Continuous (density A q y i) ∧ Integrable (density A q y i) A.D.μ ∧
    Tendsto (fun n => (∑ᶠ p, massAt (P n) (X n) p i) / H n) u
      (𝓝 (∫ v, density A q y i v ∂A.D.μ)) := by
  have he := regular_stages hr hp hx
  have hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp (hne i)
  have hf := (he.and hn).mono fun _ h => row_finite h.1 h.2 i
  have hl := row_limit A hr hp hx i
  obtain ⟨g,hi,hg,ht⟩ := A.D.realize (d := fun z => rowValue (P z.1) (X z.1) i z.2)
    hf (fun v => ⟨_,hl v⟩)
  have eq : density A q y i = g := funext fun v => tendsto_nhds_unique (hl v) (hg v)
  rw [eq]
  refine ⟨g.continuous,hi,ht.congr' ?_⟩
  filter_upwards [he,hn] with n hr' hn'
  exact congrArg (· / H n) (row_mean hr' hn' i)

/-- Equation (excess-integral). No independence assumption and no
prior Diophantine inequality are required for this identity. -/
theorem excess_integral [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, values u X i = φ (y i)) (hne : ∀ i, values u X i ≠ 0) :
    Integrable (fun v => (∑ i, density A q y i v) - once A q y v) A.D.μ ∧
    Tendsto (fun n => (sumDepth (P n) (X n) - radical (P n) (X n)) / H n) u
      (𝓝 (∫ v, (∑ i, density A q y i v) - once A q y v ∂A.D.μ)) := by
  have hi (i : I) := (row_integral A hr hp hx hne i).2
  have hh := integrable_finsetSum Finset.univ (fun i _ => (hi i).1)
  have hw := once_integral A hr hp hx hne
  refine ⟨hh.sub hw.1,?_⟩
  rw [integral_sub hh hw.1,integral_finsetSum _ (fun i _ => (hi i).1)]
  exact ((tendsto_finsetSum Finset.univ (fun i _ => (hi i).2)).sub hw.2).congr
    fun n => by simp only [sumDepth,Finset.sum_div,sub_div]

/-- Pointwise formula, including points at infinity and the locus
where the ambient logarithmic value group is dense. -/
theorem density_formula [Countable E] (hr : Regular q y) (hp : Represents φ q P)
    (hx : ∀ i, values u X i = φ (y i)) (hne : ∀ i, values u X i ≠ 0) (v : RatFibre u) :
    (∀ i, 0 ≤ density A q y i v) ∧
      once A q y v = cutoff (largest (fun i => density A q y i v)) (A.spacing v) ∧
      once A q y v ≤ ∑ i, density A q y i v := by
  have hn : ∀ᶠ n in u, ∀ i, X n i ≠ 0 :=
    eventually_all.mpr fun i => Ultrafield.mk_ne_zero.mp (hne i)
  have h (i) : 0 ≤ density A q y i v := by
    refine ge_of_tendsto (row_limit A hr hp hx i v) ?_
    filter_upwards [v.tendsto_fst.eventually ((regular_stages hr hp hx).and hn)] with z hz
    apply div_nonneg _ (A.D.pos z).le
    rw [rowValue]
    split
    · rename_i ht
      rcases z with ⟨n,w|w⟩
      · simp [step] at ht
      have he : vp (primeEquiv w) = (Place.fin w).abv := by simp [vp]
      rw [← he,row_depth _ hz.1 hz.2]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        exact_mod_cast (primeEquiv w).property.one_le))
    · exact le_rfl
  have e : once A q y v = cutoff (largest (fun i => density A q y i v)) (A.spacing v) := by
    let T := {z : RatSite ι | 0 < step z.2}
    by_cases hv : v ∈ patch u T
    · have he : unionLog (A.abs v) q y = largest (fun i => density A q y i v) := by
        have hi (i) : density A q y i v = rowContact (A.abs v) q y i :=
          Set.indicator_of_mem hv _
        simp only [hi]
        apply le_antisymm
        · apply largest_le
          rintro ⟨i,j⟩
          exact (le_largest (fun k => contact (A.abs v) (q i k) (y i)) j).trans
            (le_largest (fun a => rowContact (A.abs v) q y a) i)
        exact largest_le fun i => largest_le fun j => le_largest
          (fun a : Σ i, Option (J i) => contact (A.abs v) (q a.1 a.2) (y a.1)) ⟨i,j⟩
      rw [once,he]
    have hv' : ∀ᶠ z in v.val, z ∉ T := Ultrafilter.compl_mem_iff_notMem.mpr hv
    have h₀ : once A q y v = 0 := by
      refine tendsto_nhds_unique (contact_limit A hr hp hx hne v) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hv'] with z hz
      have h₀ := le_antisymm (not_lt.mp (show ¬0 < step z.2 from hz)) (step_nonneg _)
      simp [contactStep,h₀]
    have hl : largest (fun i => density A q y i v) = 0 := by
      obtain ⟨i,hi⟩ := largest_eq fun i => density A q y i v
      exact hi.trans (Set.indicator_of_notMem hv _)
    rw [h₀,hl]
    simp [cutoff]
  refine ⟨h,e,?_⟩
  obtain ⟨i,hi⟩ := largest_eq fun i => density A q y i v
  rw [e,hi]
  apply le_trans _ (Finset.single_le_sum (f := fun k => density A q y k v)
    (fun k _ => h k) (Finset.mem_univ i))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_left _ _)).trans_eq
    (ENNReal.toReal_ofReal (h i))

/-- The excess and all the row densities for moving marks on one
spectral fibre. The hypotheses allow algebraic dependence. -/
theorem excess_on_fibre (hh : Tendsto H u atTop)
    (hb : ∀ i, ∃ C, ∀ᶠ n in u, height (X n i) ≤ C * H n)
    (hp : ∀ i j b, Tiny u H (fun n => coeff (P n i j) b))
    (hr : ∀ᶠ n in u, Regular (P n) (X n)) (hne : ∀ i, values u X i ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Countable E) (φ : E →+* Q u) (A : System u H φ)
      (m : Marks E J) (x : I → E), Represents φ m P ∧ (∀ i, values u X i = φ (x i)) ∧
      (∀ i, Continuous (density A m x i) ∧ Integrable (density A m x i) A.D.μ) ∧
      (∀ v, once A m x v = cutoff (largest (fun i => density A m x i v)) (A.spacing v) ∧
        once A m x v ≤ ∑ i, density A m x i v) ∧
      Integrable (fun v => (∑ i, density A m x i v) - once A m x v) A.D.μ ∧
      Tendsto (fun n => (sumDepth (P n) (X n) - radical (P n) (X n)) / H n) u
        (𝓝 (∫ v, (∑ i, density A m x i v) - once A m x v ∂A.D.μ)) := by
  obtain ⟨E,_,_,φ,A,m,x,hp',hx⟩ := realize_marks hh hb hp
  have h := regular_lift hr hp' hx
  have hi i := row_integral A h hp' hx hne i
  exact ⟨E,inferInstance,inferInstance,φ,A,m,x,hp',hx,fun i => ⟨(hi i).1,(hi i).2.1⟩,
    fun v => (density_formula A h hp' hx hne v).2,excess_integral A h hp' hx hne⟩

end VojtaGVF.Marked
