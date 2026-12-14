module

public import VojtaGVF.LocalFrame
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise

@[expose] public section
noncomputable section
open OAI.NumberTheory.Vojta.Geometry

namespace VojtaGVF.Intrinsic

/-!
A finite family of comparisons of absolute values can be read in a
valuation ring of the entire function field over the small constants.
Only finitely many constants need to be included in the measured system.
-/
section Patterns
open Filter Topology MeasureTheory IntermediateField
open scoped Classical
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open Adelic Sequences

variable {M E I J : Type} [Field E] (base : M → E)

variable {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop}
  (φ : E →+* Global.L F hh)
  (hm : ∀ c, (φ (base c)).val ∈ small hh)

def Matches {L : Type} [Field L] (e : L →+* E) (s : Finset E) (v : AbsoluteValue L ℝ)
    (O : ValuationSubring E) : Prop :=
  ∀ x y, e x ∈ s → e y ∈ s → y ≠ 0 → (v x ≤ v y ↔ e x / e y ∈ O)

include hm in
/-- A simultaneous realization for a finite family over a possibly
uncountable field of small constants, with varying number fields. -/
theorem realize [CharZero E] (s : Finset E) :
    ∃ L : IntermediateField ℚ E, Countable L ∧ (∀ x ∈ s, x ∈ L) ∧
      ∃ A : System u H ((Ultrafield.bddHeight hh).subtype.comp (φ.comp L.val.toRingHom)),
        ∀ᵐ v ∂A.D.μ, ∃ O : ValuationSubring E, (∀ c, base c ∈ O) ∧
          Matches L.val.toRingHom s (A.abs v) O := by
  obtain ⟨t,ht⟩ := finite_pattern base ((s ×ˢ s).image fun p => p.1 / p.2)
  let d := s ∪ t.image base
  let L := adjoin ℚ (d : Set E)
  have : Algebra.EssFiniteType ℚ L := essFiniteType_iff.mpr (fg_adjoin_of_finite d.finite_toSet)
  have hL := countableField L
  let ψ := (Ultrafield.bddHeight hh).subtype.comp (φ.comp L.val.toRingHom)
  obtain ⟨A⟩ := Adelic.ordinary hh ψ (fun x => Ultrafield.mem_bddHeight.mp (φ x).property)
  refine ⟨L,hL,fun _ hx => subset_adjoin _ _ (Finset.mem_union_left _ hx),A,?_⟩
  filter_upwards [A.units] with v hu
  have hna := A.nonarch v
  generalize A.abs v = av at hu hna ⊢
  let P := (Gauss.toValuation av hna).valuationSubring
  obtain ⟨V,hV⟩ := RZ.exists_extension L.val.toRingHom P
  have he (x : L) : L.val.toRingHom x ∈ V ↔ av x ≤ 1 := by
    change x ∈ V.comap L.val.toRingHom ↔ _
    rw [hV]
    rfl
  have hv (c) (hc : c ∈ t) : base c ∈ V := by
    let z : L := ⟨base c,subset_adjoin _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))⟩
    apply (he z).mpr
    by_cases hz : z = 0
    · rw [hz,map_zero]
      exact zero_le_one
    exact (hu _ hz (hm c)).le
  obtain ⟨O,ho,hO⟩ := ht V hv
  refine ⟨O,ho,fun x y hx hy hn => ?_⟩
  have hxy : (L.val.toRingHom x,L.val.toRingHom y) ∈ s ×ˢ s :=
    Finset.mem_product.mpr ⟨hx,hy⟩
  have hx' := hO _ (Finset.mem_image_of_mem _ hxy)
  change _ ↔ (L.val.toRingHom x / L.val.toRingHom y ∈ O)
  have hh' := he (x / y)
  rw [map_div₀,map_div₀,div_le_one (av.pos hn)] at hh'
  exact hh'.symm.trans hx'.symm

/-- Comparison of two finitely generated fractional ideals over O.
A zero generator may be ignored. -/
def Dominated (O : ValuationSubring E) (a : I → E) (b : J → E) : Prop :=
  ∃ j, b j ≠ 0 ∧ ∀ i, a i / b j ∈ O

open Projective
variable [Fintype I] [Fintype J] {L : Type} [Field L] {e : L →+* E} {s : Finset E}
  {v : AbsoluteValue L ℝ} {O : ValuationSubring E}

theorem Matches.compare (h : Matches e s v O)
    {a : I → L} {b : J → L} (ha : a ≠ 0) (hb : b ≠ 0)
    (sa : ∀ i, e (a i) ∈ s) (sb : ∀ j, e (b j) ∈ s) :
    logMax v a ≤ logMax v b ↔ Dominated O (e ∘ a) (e ∘ b) := by
  have : Nonempty I := (Function.ne_iff.mp ha).nonempty
  have : Nonempty J := (Function.ne_iff.mp hb).nonempty
  change Real.log (normMax v a) ≤ Real.log (normMax v b) ↔ _
  rw [Real.log_le_log_iff (pos v ha) (pos v hb)]
  constructor
  · intro hab
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j => v (b j))
    have hn : b j ≠ 0 := by
      intro hz
      have h0 := pos v hb
      rw [normMax,← hj,hz,map_zero] at h0
      exact (lt_irrefl _ h0)
    refine ⟨j,(map_ne_zero e).mpr hn,fun i =>
      (h _ _ (sa i) (sb j) hn).mp ?_⟩
    exact (le_ciSup (Set.finite_range (fun k => v (a k))).bddAbove i).trans (hab.trans_eq hj.symm)
  · rintro ⟨j,hj,hij⟩
    refine ciSup_le fun i => ?_
    exact ((h _ _ (sa i) (sb j) ((map_ne_zero e).mp hj)).mpr (hij i)).trans
      (le_ciSup (Set.finite_range (fun k => v (b k))).bddAbove j)

end Patterns

section CommonMeasure
open Filter Topology MeasureTheory
open scoped Classical ENNReal
open OAI.NumberTheory.Transcendence.Arith
open Adelic Sequences Joint LinearSystem Global

variable {M E I J B C : Type} [Field E] [Fintype I] [Fintype J] [Fintype B] [Fintype C]
  {ι : Type} {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {u : Ultrafilter ι} {H : ι → ℝ} {hh : Tendsto H u atTop} (φ : E →+* L F hh)
  {a : I → E} {b : J → E} {c : B → E} {d : C → E}

def degree (a : I → E) := raw hh (φ ∘ a)

def contact (a : I → E) (b : J → E) :=
  limUnder u (fun n => (∑ᶠ w : Place (F n), w.weight * once w
    (logMax w.abv (atStage hh (φ ∘ a) n) - logMax w.abv (atStage hh (φ ∘ b) n))) / H n)

omit [Fintype I] in
lemma map_ne {K : Type} [Field K] (e : E →+* K) (ha : a ≠ 0) : e ∘ a ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  exact fun h => (map_ne_zero e).mpr hi (congrFun h i)

theorem degree_prod (ha : a ≠ 0) (hb : b ≠ 0) :
    degree φ (products a b) = degree φ a + degree φ b := by
  have eq : φ ∘ products a b = products (φ ∘ a) (φ ∘ b) := by ext; simp [products]
  have he := Global.tensor hh (φ ∘ a) (φ ∘ b)
  rw [of_ne _ (products_ne_zero (map_ne φ ha) (map_ne φ hb)),
    of_ne _ (map_ne φ ha), of_ne _ (map_ne φ hb), ← WithBot.coe_add,
    ← eq, WithBot.coe_inj] at he
  exact he

section
variable {K : Type} [Field K] [Countable K] (e : K →+* E)
  (A : System u H ((Ultrafield.bddHeight hh).subtype.comp (φ.comp e)))
  {x : I → K} {y : J → K}

lemma restrict_degree (hx : x ≠ 0) : degree φ (e ∘ x) = ht A x :=
  (ht_eq_raw (φ.comp e) A hx).symm

lemma restrict_contact (hx : x ≠ 0) (hy : y ≠ 0) : contact φ (e ∘ x) (e ∘ y) = count A x y :=
  (count_lim A hx hy (X := fun i => (φ (e (x i))).val.rep)
    (Y := fun j => (φ (e (y j))).val.rep) (fun _ => Ultrafield.mk_rep _)
      (fun _ => Ultrafield.mk_rep _)).limUnder_eq

end

omit [Fintype I] in
lemma lift_tuple [CharZero E] {K : IntermediateField ℚ E} (ha : a ≠ 0) (h : ∀ i, a i ∈ K) :
    ∃ x : I → K, x ≠ 0 ∧ K.val.toRingHom ∘ x = a := by
  let x (i) : K := ⟨a i,h i⟩
  refine ⟨x, fun he => ha ?_, rfl⟩
  change K.val.toRingHom ∘ x = 0
  rw [he]
  ext i
  simp

lemma Matches.lift {K : Type} [Field K] {e : K →+* E} {s : Finset E} {v : AbsoluteValue K ℝ}
    {O : ValuationSubring E} (h : Matches e s v O)
    {x : I → K} {y : J → K} (hx : x ≠ 0) (hy : y ≠ 0) (ex : e ∘ x = a) (ey : e ∘ y = b)
    (ha : ∀ i, a i ∈ s) (hb : ∀ j, b j ∈ s) :
    logMax v x ≤ logMax v y ↔ Dominated O a b := by
  subst a b
  exact h.compare hx hy ha hb

variable [CharZero E] (base : M → E) (hm : ∀ c, (φ (base c)).val ∈ small hh)

include hm in
theorem degree_le (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ O : ValuationSubring E, (∀ c, base c ∈ O) → Dominated O a b) :
    degree φ a ≤ degree φ b := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  obtain ⟨K,hK,hs,A,hA⟩ := realize base φ hm s
  obtain ⟨x,hx,ex⟩ := lift_tuple (K := K) ha (fun i => hs _ (by simp [s]))
  obtain ⟨y,hy,ey⟩ := lift_tuple (K := K) hb (fun j => hs _ (by simp [s]))
  rw [← ex,← ey,restrict_degree _ _ A hx,restrict_degree _ _ A hy]
  refine integral_mono_ae (integrable A hx) (integrable A hy) ?_
  filter_upwards [hA] with v hv
  obtain ⟨O,ho,he⟩ := hv
  exact (he.lift hx hy ex ey (by simp [s]) (by simp [s])).mpr (h O ho)

include hm in
/-- Inclusion of the loci of strict comparison gives the inequality of
truncated contacts, with coefficient one, on the same evaluation fields. -/
theorem contact_le (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ O : ValuationSubring E, (∀ r, base r ∈ O) →
      ¬ Dominated O a b → ¬ Dominated O c d) : contact φ a b ≤ contact φ c d := by
  let s := Finset.univ.image a ∪ Finset.univ.image b ∪ Finset.univ.image c ∪ Finset.univ.image d
  obtain ⟨K,hK,hs,A,hA⟩ := realize base φ hm s
  obtain ⟨x,hx,ex⟩ := lift_tuple (K := K) ha (fun i => hs _ (by simp [s]))
  obtain ⟨y,hy,ey⟩ := lift_tuple (K := K) hb (fun j => hs _ (by simp [s]))
  obtain ⟨z,hz,ez⟩ := lift_tuple (K := K) hc (fun i => hs _ (by simp [s]))
  obtain ⟨t,ht,et⟩ := lift_tuple (K := K) hd (fun j => hs _ (by simp [s]))
  rw [← ex,← ey,← ez,← et,restrict_contact _ _ A hx hy,restrict_contact _ _ A hz ht]
  have g {D : Type} [Fintype D] {w : D → K} (hw : w ≠ 0) :=
    logMaxTest A.asLimit hw (X := fun i => (φ (w i)).val.rep) (fun _ => Ultrafield.mk_rep _)
  refine ((g hx).sub (g hy)).support_mono ((g hz).sub (g ht)) ?_
  filter_upwards [hA] with v hv
  obtain ⟨O,ho,he⟩ := hv
  change 0 < logMax (A.abs v) x - logMax (A.abs v) y →
    0 < logMax (A.abs v) z - logMax (A.abs v) t
  rw [sub_pos,sub_pos,← not_le,← not_le,he.lift hx hy ex ey (by simp [s]) (by simp [s]),
    he.lift hz ht ez et (by simp [s]) (by simp [s])]
  exact h O ho

/-- Both counts and their common relation to the height. The second sum
counts with multiplicity and takes a positive part at every place, so it
also bounds that sum over any selection of good finite places. -/
def Effective (a : I → E) (b : J → E) : Prop :=
  0 ≤ contact φ a b ∧ contact φ a b ≤ degree φ a - degree φ b ∧
  ∀ (X : I → ∀ i, F i) (Y : J → ∀ i, F i),
    (∀ j, Ultrafield.mk (X j) = (φ (a j)).val) → (∀ j, Ultrafield.mk (Y j) = (φ (b j)).val) →
    let l (i) (w : Place (F i)) :=
      logMax w.abv (fun j => X j i) - logMax w.abv (fun j => Y j i)
    Tendsto (fun i => (∑ᶠ w, w.weight * once w (l i w)) / H i) u (𝓝 (contact φ a b)) ∧
    Tendsto (fun i => (∑ᶠ w, w.weight * max 0 (l i w)) / H i) u (𝓝 (degree φ a - degree φ b))

include hm in
theorem effective (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ O : ValuationSubring E, (∀ c, base c ∈ O) → Dominated O b a) :
    Effective φ a b := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  obtain ⟨K,hK,hs,A,hA⟩ := realize base φ hm s
  obtain ⟨x,hx,ex⟩ := lift_tuple (K := K) ha (fun i => hs _ (by simp [s]))
  obtain ⟨y,hy,ey⟩ := lift_tuple (K := K) hb (fun j => hs _ (by simp [s]))
  have hn : ∀ᵐ v ∂A.D.μ, 0 ≤ logMax (A.abs v) x - logMax (A.abs v) y := by
    filter_upwards [hA] with v hv
    obtain ⟨O,ho,he⟩ := hv
    exact sub_nonneg.mpr ((he.lift hy hx ey ex (by simp [s]) (by simp [s])).mpr (h O ho))
  unfold Effective
  rw [← ex,← ey,restrict_degree _ _ A hx,restrict_degree _ _ A hy,restrict_contact _ _ A hx hy]
  exact ⟨integral_nonneg fun _ => ENNReal.toReal_nonneg, count_le_of_nonneg A hx hy hn,
    fun _ _ hX hY => ⟨count_lim A hx hy hX hY,multiplicity_lim_of_nonneg A hx hy hn hX hY⟩⟩

end CommonMeasure

section PointFrame
open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence
variable {M E I J : Type} [Field M] [Field E] {X : Scheme.{0}}
  {π : X ⟶ Sp M} [IsProper π] {A : X.Line}
  {a : I → X.Raw} {b : J → X.Raw} {O : ValuationSubring E} {z : X.pt E}

/-- The point need not be generic or the variety integral. -/
lemma lift_point (h : ∀ c, (π.pt z).toRingHom c ∈ O) :
    ∃ w : X.pt O, w.map (algebraMap O E) = z := by
  obtain ⟨w,_,hw⟩ := (π.existsUnique_val (Sp.pt ((π.pt z).toRingHom.codRestrict O h)) z
    (by rw [Sp.pt_map]; exact (Sp.pt_toRingHom (π.pt z)).symm)).exists
  exact ⟨w,hw⟩

lemma nonzero (z : X.pt E) (ha : A.Generates a) : z.eval ∘ a ≠ 0 := by
  obtain ⟨i,hi⟩ := ha.exists_isUnit z.support
  exact fun h => (z.eval_ne_zero_iff (a i)).mpr hi (congrFun h i)

/-- At a centre, evaluation in a frame gives an integral scalar. Its
invertibility detects avoidance of the zero scheme. -/
lemma evaluation (w : X.pt O) (hw : w.map (algebraMap O E) = z) (A : X.Line) :
    ∃ t : E, t ≠ 0 ∧ ∀ s : X.Raw, A.RegAt w.support s →
      ∃ r : O, (r : E) = t * z.eval s ∧ (IsUnit r ↔ IsUnit (s w.support)) := by
  obtain ⟨u,hu⟩ := A.exists_frame' w.support
  refine ⟨z.eval (u⁻¹ : X.Rawˣ).val, ((u⁻¹ : X.Rawˣ).isUnit.map z.eval).ne_zero,fun s hs => ?_⟩
  let g : X.Raw := (u⁻¹ : X.Rawˣ).val * s
  refine ⟨w.eval g,?_,?_⟩
  · have he := w.eval_map_of_reg (algebraMap O E) g (hu.frame_iff'.mp hs)
    rw [hw,show g = (u⁻¹ : X.Rawˣ).val * s from rfl,map_mul] at he
    exact he.symm
  · rw [w.eval_def,isUnit_map_iff,show g = (u⁻¹ : X.Rawˣ).val * s from rfl,Pi.mul_apply,IsUnit.mul_iff,
      and_iff_right (Pi.isUnit_iff.mp (u⁻¹ : X.Rawˣ).isUnit _)]

lemma ratio {s r : O} (hr : IsUnit r) : (s : E) / (r : E) ∈ O := by
  obtain ⟨q,rfl⟩ := hr
  have he : (↑(q⁻¹ : Oˣ) : O).val = (q.val.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    change algebraMap O E _ * algebraMap O E _ = _
    rw [← map_mul,Units.inv_mul,map_one]
  rw [div_eq_mul_inv,← he]
  exact mul_mem s.prop (q⁻¹ : Oˣ).val.prop

lemma dom_of_unit (w : X.pt O) (hw : w.map (algebraMap O E) = z)
    (ha : ∀ i, A.Reg (a i)) (hb : ∀ j, A.Reg (b j)) (hu : ∃ j, IsUnit (b j w.support)) :
    Dominated O (z.eval ∘ a) (z.eval ∘ b) := by
  obtain ⟨t,ht,he⟩ := evaluation w hw A
  obtain ⟨j,hj⟩ := hu
  obtain ⟨s,es,hs⟩ := he _ (hb j _)
  have hn : (s : E) ≠ 0 := ((hs.mpr hj).map (algebraMap O E)).ne_zero
  refine ⟨j,right_ne_zero_of_mul (es.symm.trans_ne hn),fun i => ?_⟩
  obtain ⟨r,er,_⟩ := he _ (ha i _)
  have h := ratio (s := r) (hs.mpr hj)
  rw [er,es,mul_div_mul_left _ _ ht] at h
  exact h

lemma frame_iff (w : X.pt O) (hw : w.map (algebraMap O E) = z)
    (ha : A.Generates a) (hb : ∀ j, A.Reg (b j)) :
    Dominated O (z.eval ∘ a) (z.eval ∘ b) ↔ ∃ j, IsUnit (b j w.support) := by
  obtain ⟨t,ht,he⟩ := evaluation w hw A
  constructor
  · rintro ⟨j,hj,hij⟩
    obtain ⟨i,hi⟩ := ha.exists_isUnit w.support
    obtain ⟨r,er,hr⟩ := he _ (ha.reg i _)
    obtain ⟨s,es,hs⟩ := he _ (hb j _)
    have hn : (s : E) ≠ 0 := es.trans_ne (mul_ne_zero ht hj)
    have hq : (r : E) / (s : E) ∈ O := by
      rw [er,es,mul_div_mul_left _ _ ht]
      exact hij i
    let q : O := ⟨_,hq⟩
    have eq : s * q = r := Subtype.ext (mul_div_cancel₀ _ hn)
    exact ⟨j,hs.mp (IsUnit.mul_iff.mp (eq.symm ▸ hr.mpr hi)).1⟩
  · exact dom_of_unit w hw ha.reg hb

end PointFrame

end VojtaGVF.Intrinsic
