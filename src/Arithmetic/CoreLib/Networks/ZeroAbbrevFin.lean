module

public import Arithmetic.CoreLib.Networks.RecTheoremPlane
import Arithmetic.CoreLib.Networks.ExtLeMulExp
import Arithmetic.CoreLib.Networks.DirProjLeMaxDirProj

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSEqImpEq
open Flat (halfPerimeter)

def logPlus (δ : ℝ) : Plane := !₂[-δ, 0]

def logPlusAddZero (δ : ℝ) : Fin 2 → Plane := ![logPlus δ, logPlus δ + !₂[0, 1]]

def zeroAddZero : Fin 2 → Plane := ![0, 0 + !₂[0, 1]]

private theorem zeroAdd_eq_zero_one : zeroAddZero = ![0, !₂[0, 1]] := by rw [zeroAddZero, zero_add]

private theorem logPlus_eq_sub_zero (δ : ℝ) : logPlusAddZero δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [logPlusAddZero, logPlus]
  congr 2
  ext i
  fin_cases i <;> simp

private theorem halfPerimeter_elim_zeroAdd_logPlus {δ : ℝ} (hδ : 0 ≤ δ) : halfPerimeter (Sum.elim zeroAddZero (logPlusAddZero δ)) - halfPerimeter zeroAddZero = δ := by
  have h0 : (0 : Plane) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr : Set.range (Sum.elim zeroAddZero (logPlusAddZero δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, zeroAdd_eq_zero_one, logPlus_eq_sub_zero, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [halfPerimeter_eq_halfPerimeter _ _ hr, halfPerimeter_zero_eq_sub (by linarith) (by linarith) zero_le_one, zeroAdd_eq_zero_one, halfPerimeter_eq_dist,
    dist_zero_left, NSAbsDirProj.norm_eq_sqrt_zero]
  simp
  ring

private theorem le_halfPerimeter_elim_logPlus {V : Type} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) (y : V → Plane) {u v : V} (hu : y u = 0)
    (fn94 : y v = 0 + !₂[0, 1]) (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ halfPerimeter (Sum.elim y (logPlusAddZero δ)) - halfPerimeter y := by
  have : Nonempty V := ⟨u⟩
  rw [zero_add] at fn94
  conv_lhs => rw [← halfPerimeter_elim_zeroAdd_logPlus hδ]
  simp only [halfPerimeter_eq_mul_range2]
  refine NSAbsDirProj.mul_sub_mul_le_mul_sub_mul (NSAbsDirProj.isBounded_range2 _) (NSAbsDirProj.isBounded_range2 _) (NSAbsDirProj.isBounded_range2 _)
    (NSAbsDirProj.isBounded_range2 _) fun θ => ?_
  have hmono : fn191 (Set.range y) θ ≤ fn191 (Set.range (Sum.elim y (logPlusAddZero δ))) θ :=
    NSAbsDirProj.range_le2 fun w => NSAbsDirProj.dirProj_le_range (Sum.elim y (logPlusAddZero δ)) (.inl w) θ
  have h8 : fn191 (Set.range zeroAddZero) θ = max (dirProj θ 0) (dirProj θ !₂[0, 1]) := by rw [zeroAdd_eq_zero_one, NSAbsDirProj.range_eq_max_dirProj2]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have : fn191 (Set.range (Sum.elim zeroAddZero (logPlusAddZero δ))) θ ≤ fn191 (Set.range zeroAddZero) θ := by
      refine NSAbsDirProj.range_le2 ?_
      rintro (i | i)
      · exact NSAbsDirProj.dirProj_le_range zeroAddZero i θ
      · rw [h8, logPlus_eq_sub_zero]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact NSAbsDirProj.dirProj_le_max_dirProj (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1 : fn191 (Set.range y) θ ≤ fn191 (Set.range zeroAddZero) θ := h8 ▸ NSAbsDirProj.range_le2 fun w =>
      NSAbsDirProj.dirProj_le_max_dirProj (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2 : fn191 (Set.range (Sum.elim zeroAddZero (logPlusAddZero δ))) θ ≤ fn191 (Set.range (Sum.elim y (logPlusAddZero δ))) θ := by
      refine NSAbsDirProj.range_le2 ?_
      rintro (i | i)
      · rw [zeroAdd_eq_zero_one]
        fin_cases i
        exacts [hu ▸ NSAbsDirProj.dirProj_le_range (Sum.elim y (logPlusAddZero δ)) (.inl u) θ,
          fn94 ▸ NSAbsDirProj.dirProj_le_range (Sum.elim y (logPlusAddZero δ)) (.inl v) θ]
      · exact NSAbsDirProj.dirProj_le_range (Sum.elim y (logPlusAddZero δ)) (.inr i) θ
    linarith

private theorem halfPerimeter_elim_unit_eq {δ : ℝ} (hδ : 0 ≤ δ) (t : Plane) :
    halfPerimeter (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => logPlus δ + t) - halfPerimeter (fun _ : Unit => 0 + t) = δ := by
  have hr : Set.range (Sum.elim (fun _ : Unit => 0 + t) fun _ : Unit => logPlus δ + t) = Set.range ![0 + t, logPlus δ + t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [halfPerimeter_eq_halfPerimeter _ _ hr, halfPerimeter_eq_dist, halfPerimeter_eq_gt_eq_zero, dist_add_right, dist_zero_left, NSAbsDirProj.norm_eq_sqrt_zero]
  simp [logPlus, Real.sqrt_sq hδ]

private theorem zero_plane_mem_segment {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (0 : Plane) ∈ segment ℝ (logPlus δ) !₂[x, 0] := by
  have hpos : 0 < x + δ := by linarith
  refine ⟨x / (x + δ), δ / (x + δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [logPlus]; ring
  · simp [logPlus]

variable (F : Flat) {q : ℕ} {n : Fin q → ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ)

def zeroAbbrevFin (x : Fin q → ℝ) (r : Fin q) : Plane := !₂[x r, 0]

abbrev eqGtOneEqGtEqOption (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : Plane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : Network :=
  eqGt20 1 (fun k => eqOptionFinEqRec n p₀ (zeroAbbrevFin (z k)) (d k)) (fun i => eqOptionFinEqRec n p₀ (zeroAbbrevFin (x i)) (c i)) m

abbrev recRecOneEq (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (p₀ : Plane) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : (κ × ι) × Fin4 n → ∀ v, (eqGtOneEqGtEqOption n m p₀ z d x c).X v :=
  recRecOneOne 1 m (fun k => recTheoremPlane p₀ (zeroAbbrevFin (z k)) (d k)) fun i => recTheoremPlane p₀ (zeroAbbrevFin (x i)) (c i)

variable (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ) (c : ι → ℝ)

theorem eqSum_eqGt_eq_gt_one_recRec (p₀ : Plane) : EqSumEq (eqGtOneEqGtEqOption n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (recRecOneEq n m p₀ z d x c) :=
  eqSum_eqGt_eq_gt 1 m (fun _ => eqProp_eqOption_recTheorem _ _ _) fun _ => eqProp_eqOption_recTheorem _ _ _

theorem eqGt_recRec_eq_one (p₀ : Plane) (σ) : (eqGtOneEqGtEqOption n m p₀ z d x c).fn149 (recRecOneEq n m p₀ z d x c σ) =
    d σ.1.1 + c σ.1.2 - 1 * Real.log (Fintype.card (Fin4 n)) := by
  rw [eqGt_eq_add_eq, eqOption_eq, eqOption_eq]

private theorem recOne_eq_recOne {A : Type} {a : ι → LabelledNetwork A} (ψ : ∀ i, A → ∀ l, (a i).X l) {i i' : ι} {ω ω' : A}
    (hi : i = i') (hω : ω = ω') (l) : recOneEq a ψ (i, ω) l = recOneEq a ψ (i', ω') l := by rw [hi, hω]

abbrev extZeroEq (n : Fin q → ℕ) (m : Matrix κ ι ℚ) (δ : ℝ) (z : κ → Fin q → ℝ) (d : κ → ℝ) (x : ι → Fin q → ℝ)
    (c : ι → ℝ) : Network :=
  ext (eqGtOneEqGtEqOption n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (recRecOneEq n m 0 z d x c) Prod.snd (logPlusAddZero δ)

instance : MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (Fin4 n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩

theorem eqGt_zero_mul_exp {δ : ℝ} (hδ : 0 ≤ δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) {G : ℝ} (hG : 0 < G) :
    (eqGtOneEqGtEqOption n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (Fin4 n)) / G) ≤
      (extZeroEq n m δ z d x c).ex F G := by
  have hC := EqSumEq.mul_exp_halfPerimeter_elim F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ : κ × ι => m σ.1 σ.2)
    (eqSum_eqGt_eq_gt_one_recRec (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((eqImp_eqGt_recRec_eq 1 m (fn225 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (logPlusAddZero δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Network.zero_le14 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine le_halfPerimeter_elim_logPlus hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top : ∀ p : Plane, 0 ≤ p 0 → p 1 = 0 → let p' : Plane := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low : ∀ p : Plane, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg : ∀ (g : ∀ r, Equiv.Perm (Fin (n r))) (p : Fin q → Plane) (c : ℝ) l (ω ω' : Fin4 n),
        recTheoremPlane 0 p c ω l = recTheoremPlane 0 p c ω' l → recTheoremPlane 0 p c (g • ω) l = recTheoremPlane 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : Fin4 n → Fin4 n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact recOne_some_eq_recOne (ψ := fun k ω => recTheoremPlane (n := n) 0 (zeroAbbrevFin (z k)) (d k) (g • ω))
        (ψ' := fun k => recTheoremPlane (n := n) 0 (zeroAbbrevFin (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact recOne_some_eq_recOne (ψ := fun i ω => recTheoremPlane (n := n) 0 (zeroAbbrevFin (x i)) (c i) (g • ω))
        (ψ' := fun i => recTheoremPlane (n := n) 0 (zeroAbbrevFin (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have h8 : ∀ {X : Type} (o o' : Option X), o.elim (0 : ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, h8 _ _, rfl, h8 _ _]

theorem extZero_le_eqGt_zero [Nonempty (Fin4 n)] {δ : ℝ} (hδ : 0 ≤ δ) {G : ℝ} (hG : 0 < G) :
    (extZeroEq n m δ z d x c).ex F G ≤
      (eqGtOneEqGtEqOption n m 0 z d x c).ex F G * Real.exp (δ * Real.log (Fintype.card (Fin4 n)) / G) := by
  have h := (eqSum_eqGt_eq_gt_one_recRec (n := n) m z d x c 0).ext_le_mul_exp F Prod.snd zeroAddZero ?_ (logPlusAddZero δ) hG
  · rwa [halfPerimeter_elim_zeroAdd_logPlus hδ] at h
  · intro u
    fin_cases u
    · exact (eqImp_eqGt_recRec_eq 1 m (fn225 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (eqImp_eqGt_recRec_add 1 m (fn225 := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2

abbrev eqOptionLogPlusZeroAbbrev (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : LabelledNetwork (Fin4 n) :=
  (eqOptionFinEqRec n (logPlus δ) (zeroAbbrevFin x) c).eq18 (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0

abbrev recEqEqGt (n : Fin q → ℕ) (δ : ℝ) (x : Fin q → ℝ) (c : ℝ) : Fin4 n → ∀ l, (eqOptionLogPlusZeroAbbrev n δ x c).X l :=
  recEqGtTheoremEqProp (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (recTheoremPlane (logPlus δ) (zeroAbbrevFin x) c)

theorem eqOption_existsFintype_eqOption_logPlus [Nonempty (Fin4 n)] {δ : ℝ} (hδ : 0 < δ) {x : Fin q → ℝ} (hx : ∀ r, 0 ≤ x r) (c : ℝ) :
    (eqOptionLogPlusZeroAbbrev n δ x c).ExistsFintypeImpFintypeImp (eqOptionFinEqRec n (logPlus δ) (zeroAbbrevFin x) c) := by
  obtain ⟨x2⟩ := ‹Nonempty (Fin4 n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, LabelledNetwork.Eq16.aux37 _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update x2 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (zero_plane_mem_segment hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (eqProp_eqOption_recTheorem _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ x2]

theorem extZero_le_exp_mul [Nonempty (Fin4 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r)
    (e : ℝ) {G : ℝ} (hG : 0 < G) : (extZeroEq n m δ z d x c).ex F G ≤
      Real.exp (2 * e / G) * (eqGtOneEqGtEqOption n m (logPlus δ) z (fun k => d k - e) x fun i => c i - e).ex F G := by
  let χ := fun k => recEqEqGt n δ (z k) (d k - e)
  let ψ := fun i => recEqEqGt n δ (x i) (c i - e)
  let χ₀ := fun k => recTheoremPlane (n := n) 0 (zeroAbbrevFin (z k)) (d k)
  let h6 := fun i => recTheoremPlane (n := n) 0 (zeroAbbrevFin (x i)) (c i)
  have hM := eqSum_eqGt_eq_gt 1 m (χ := χ) (ψ := ψ) (fun _ => (eqProp_eqOption_recTheorem _ _ _).eq18 _ _ _)
    fun _ => (eqProp_eqOption_recTheorem _ _ _).eq18 _ _ _
  refine ((eqSum_ext_recEq _ _).le257 hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (eqGt_le_eqGt8 F hG (fun k => eqOption_existsFintype_eqOption_logPlus hδ (hz k) _) (fun i => eqOption_existsFintype_eqOption_logPlus hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk : σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (eq_one_and_eq (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact recOne_eq_recOne χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => recOne_some_eq_recOne (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi : σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω : σ.2 = σ'.2 := funext fun r => (eq_one_and_eq (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact recOne_eq_recOne h6 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => recOne_some_eq_recOne (ψ := h6) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (eq_one_and_eq (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (eq_one_and_eq (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [ext_recEq_eq, eqGt_recRec_eq_one, eqGt_eq_add_eq, eq403, eq403, eqOption_eq, eqOption_eq]
    linarith

theorem eqGt_logPlus_eq_gt {δ : ℝ} (hδ : 0 ≤ δ) (e : ℝ) {G : ℝ} (hG : 0 < G) :
    (eqGtOneEqGtEqOption n m (logPlus δ) z (fun k => d k - e) x fun i => c i - e).ex F G ≤
      Real.exp (-(2 * e) / G) * ((extZeroEq n m δ z d x c).ex F G *
        Real.exp (δ * Real.log (Fintype.card (Option ι)) / G) *
          Real.exp (δ * Real.log (Fintype.card (Option κ)) / G)) := by
  let χ₀ := fun k => recTheoremPlane (n := n) 0 (zeroAbbrevFin (z k)) (d k)
  let h6 := fun i => recTheoremPlane (n := n) 0 (zeroAbbrevFin (x i)) (c i)
  let χ := fun k => recTheoremPlane (n := n) (logPlus δ) (zeroAbbrevFin (z k)) (d k - e)
  let ψ := fun i => recTheoremPlane (n := n) (logPlus δ) (zeroAbbrevFin (x i)) (c i - e)
  have h₁ := eqSum_ext_recEq (μ := fun σ => m σ.1.1 σ.1.2) (φ := recRecOneEq n m 0 z d x c) Prod.snd (logPlusAddZero δ)
  have h₂ := eqSum_ext_recEq (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := recEqGtTheoremImp _ (fun σ => m σ.1.1 σ.1.2) (recRecOneEq n m 0 z d x c) Prod.snd (logPlusAddZero δ))
    (fun σ => some σ.1.2) fun _ : Unit => logPlus δ + 0
  have t₂ := h₁.ext_le_mul_exp F (fun σ => some σ.1.2) (fun _ : Unit => 0 + 0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _ : Unit => logPlus δ + 0) hG
  have t₃ := h₂.ext_le_mul_exp F (fun σ => some σ.1.1) (fun _ : Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _ : Unit => logPlus δ + !₂[0, 1]) hG
  rw [halfPerimeter_elim_unit_eq hδ] at t₂ t₃
  refine ((eqSum_eqGt_eq_gt_one_recRec m z _ x _ _).le257 (eqSum_ext_recEq _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk : σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact recOne_eq_recOne χ hk hω (some ⟨k, none⟩)
    · exact recOne_some_eq_recOne (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi : σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω : σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact recOne_eq_recOne ψ hi hω (some ⟨i, none⟩)
    · exact recOne_some_eq_recOne (ψ := ψ) (ψ' := h6) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [ext_recEq_eq, ext_recEq_eq, ext_recEq_eq, eqGt_recRec_eq_one, eqGt_recRec_eq_one]
    linarith

theorem aux231 [Nonempty (Fin4 n)] {δ : ℝ} (hδ : 0 < δ) (hz : ∀ k r, 0 ≤ z k r) (hx : ∀ i r, 0 ≤ x i r) :
    let e := δ / 2 * Real.log (Fintype.card (Fin4 n))
    let L := (eqGtOneEqGtEqOption n m (logPlus δ) z (fun k => d k - e) x fun i => c i - e).ex F 1
    let H := (eqGtOneEqGtEqOption n m 0 z d x c).ex F 1
    H ≤ L ∧ L * Real.exp (-(δ * (Real.log (Fintype.card (Option ι)) + Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he : δ * Real.log (Fintype.card (Fin4 n)) / 1 = 2 * e / 1 := by simp only [e]; ring
  have h1 := (eqGt_zero_mul_exp F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (extZero_le_exp_mul F m z d x c hδ hz hx e one_pos)
  have h2 := eqGt_logPlus_eq_gt F (n := n) m z d x c hδ.le e one_pos
  have h3 := extZero_le_eqGt_zero F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

end CoreLib.Networks.NSEqImpEq
