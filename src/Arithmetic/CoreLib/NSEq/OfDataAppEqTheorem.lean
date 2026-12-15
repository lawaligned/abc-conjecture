module

public import Arithmetic.CoreLib.NSEq.TendstoEqGtApp

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace CoreLib.NSEq23
universe u
open LatticeSystem

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def fn139 (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem tendsto5 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (fn139 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem eq_gt_eq7 (c : ℝ≥0∞) : fn139 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (tendsto5 𝒰 _) tendsto_const_nhds

theorem eq_gt_add_eq4 (a b : I → ℝ≥0∞) : fn139 𝒰 (fun i => a i + b i) = fn139 𝒰 a + fn139 𝒰 b :=
  tendsto_nhds_unique (tendsto5 𝒰 _) ((tendsto5 𝒰 a).add (tendsto5 𝒰 b))

variable (M : I → LatticeSystemRelFintypeSubImp.{u} R)

def eqGtRel {ι : Type} [Fintype ι] (X Y : (LatticeSystem.piProd fun i => (M i).toLatticeSystem).Sub ι) : ℝ≥0∞ :=
  fn139 𝒰 fun i => (M i).rel (omitFintypeTheorem X i) (omitFintypeTheorem Y i)

theorem eqGt_iInf_eq_gt (S T : ∀ i, (M i).toLatticeSystem.Sub ι) :
    eqGtRel 𝒰 M (iInfOneComap S) (iInfOneComap T) = fn139 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [eqGtRel, omitFintype_iInf_eq, omitFintype_iInf_eq]

theorem fintypeSub_piProd_eq_gt_tov747052_eq_gt : FintypeSubLe (LatticeSystem.piProd fun i => (M i).toLatticeSystem) (eqGtRel 𝒰 M) where
  rel2 {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := bijective_iInf_sub_imp.2 X
    obtain ⟨T, rfl⟩ := bijective_iInf_sub_imp.2 Y
    simp only [eqGt_iInf_eq_gt, fun i => (M i).rel2 (iInf_le_iInf_iff.1 h i), eq_gt_eq7]
  fintypeSubRelEqRel X Y := by
    obtain ⟨S, rfl⟩ := bijective_iInf_sub_imp.2 X
    obtain ⟨T, rfl⟩ := bijective_iInf_sub_imp.2 Y
    simp only [← iInf_eq_iInf11, eqGt_iInf_eq_gt, Pi.inf_apply, LatticeSystemRelFintypeSubImp.fintypeSubRelEqRel]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := bijective_iInf_sub_imp.2 X
    obtain ⟨T, rfl⟩ := bijective_iInf_sub_imp.2 Y
    obtain ⟨U, rfl⟩ := bijective_iInf_sub_imp.2 Z
    simp only [eqGt_iInf_eq_gt, fun i => (M i).rel_add (iInf_le_iInf_iff.1 h i) (iInf_le_iInf_iff.1 h' i), eq_gt_add_eq4]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := bijective_iInf_sub_imp.2 X
    obtain ⟨T, rfl⟩ := bijective_iInf_sub_imp.2 Y
    simp only [← iInf_eq_gt_map, ← iInf_eq_gt_pullback, ← iInf_eq_iInf10, eqGt_iInf_eq_gt, Pi.sup_apply, LatticeSystemRelFintypeSubImp.rel_map]

def ofDataUltraSection : LatticeSystemRelFintypeSubImp.{u} R := .ofData _ (eqGtRel 𝒰 M) (fintypeSub_piProd_eq_gt_tov747052_eq_gt 𝒰 M)
end Ultra

section Closure
variable {M : LatticeSystem.{u} R} {Q : LatticeSystemRelFintypeSubImp.{u} R} (φ : M.Hom Q.toLatticeSystem)

theorem fintypeSub_eq_gt_rel : FintypeSubLe M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  rel2 h := Q.rel2 (φ.mono h)
  fintypeSubRelEqRel A B := by rw [φ.app_eq_app, Q.fintypeSubRelEqRel]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.appEqApp2, φ.fintypeMatrix2, φ.fintypeMatrix3, Q.rel_map]

def Eq12 (X : Q.toLatticeSystem.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def absExistsMem (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], Eq12 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem one_mem_absExists_iff [i : Fintype ι] {X : Q.toLatticeSystem.Sub ι} : X.1 ∈ absExistsMem φ ι ↔ Eq12 φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem app2 (A : M.Sub ι) : Eq12 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem botMem_absExists : Bot_memFintypeBot R Q.W (absExistsMem φ) where
  bot_mem ι _ := (one_mem_absExists_iff (X := ⊥)).2 (by simpa using app2 φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (one_mem_absExists_iff (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using tendsto_eq_gt5 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (one_mem_absExists_iff (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using tendsto_eq_gt9 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (one_mem_absExists_iff (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.fintypeMatrix2] using tendsto_eq_gt_map t hA⟩
  fintypeMatrixMemImpComap t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (one_mem_absExists_iff (X := Sub.pullback t ⟨_, hX⟩)).2
      ⟨fun n => (A n).pullback t, by simpa only [φ.fintypeMatrix3] using tendsto_eq_gt_pullback t hA⟩

def ofDataAbsExistsDef : LatticeSystem.{u} R := .ofData Q.W (absExistsMem φ) (botMem_absExists φ)

def appEqOne : (ofDataAbsExistsDef φ).Hom Q.toLatticeSystem where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  fintypeMatrix2 _ _ := rfl
  fintypeMatrix3 _ _ := rfl

def appEqApp : M.Hom (ofDataAbsExistsDef φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, one_mem_absExists_iff.2 (app2 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.appEqApp2 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_eq_app A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top_eq_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.appBotEqBot (ι := ι)) :) }
  fintypeMatrix2 t A := Subtype.ext (congrArg Subtype.val (φ.fintypeMatrix2 t A) :)
  fintypeMatrix3 t A := Subtype.ext (congrArg Subtype.val (φ.fintypeMatrix3 t A) :)

def ofDataAppEqTheorem : LatticeSystemRelFintypeSubImp.{u} R := .ofData (ofDataAbsExistsDef φ) _ (fintypeSub_eq_gt_rel (appEqOne φ))

theorem aux85 (X : (ofDataAppEqTheorem φ).toLatticeSystem.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((appEqOne φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (one_mem_absExists_iff (X := (appEqOne φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem cauchySeq3 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem ofData_completeVarieties (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (ofDataAppEqTheorem φ).CompleteVarieties :=
  completeVarieties2 fun ι _ X hX => by
    choose A hA using fun n : ℕ => aux85 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have imp2 : Tendsto (fun n => (φ.app ι (A n), (appEqOne φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (appEqOne φ).app ι (X n) := cauchySeq_iff_gt_zero.2 (cauchySeq_iff_gt_zero.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (cauchySeq3 hX' imp2)
    exact ⟨⟨Y.1, one_mem_absExists_iff.2 ⟨A, hY⟩⟩, tendsto_iff_tendsto_eq_gt_rel_add.2 (tendsto_iff_tendsto_eq_gt_rel_add.1 (hY.congr_uniformity imp2) :)⟩
end Closure

def fn264 (𝒰 : Ultrafilter ℕ) (M : LatticeSystemRelFintypeSubImp.{u} R) : M.toLatticeSystem.Hom (ofDataUltraSection 𝒰 fun _ => M).toLatticeSystem :=
  Hom.appEqIInf fun _ => Hom.fn177 M.toLatticeSystem

theorem ofData_eq_gt_rel (𝒰 : Ultrafilter ℕ) (M : LatticeSystemRelFintypeSubImp.{u} R) (A B : M.toLatticeSystem.Sub ι) :
    (ofDataUltraSection 𝒰 fun _ => M).rel ((fn264 𝒰 M).app ι A) ((fn264 𝒰 M).app ι B) = M.rel A B :=
  (eqGt_iInf_eq_gt 𝒰 (fun _ => M) _ _).trans (eq_gt_eq7 𝒰 _)

theorem tendsto_eq_ofData_eq {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : LatticeSystemRelFintypeSubImp.{u} R}
    {A : ℕ → M.toLatticeSystem.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (ofDataUltraSection 𝒰 fun _ => M).toLatticeSystem.Sub ι) (fun n => (fn264 𝒰 M).app ι (A n)) atTop
      (𝓝 (iInfOneComap A)) := by
  refine tendsto_iff_tendsto_eq_gt_rel_add.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (eqGt_iInf_eq_gt 𝒰 (fun _ => M) _ _) (eqGt_iInf_eq_gt 𝒰 (fun _ => M) _ _)).trans
    (eq_gt_add_eq4 𝒰 _ _).symm).trans_le (le_of_tendsto (tendsto5 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem app3 (M : LatticeSystemRelFintypeSubImp.{u} R) : ∃ (N : LatticeSystemStrictFintypeSubRel.{u} R) (φ : M.toLatticeSystem.Hom N.toLatticeSystem),
    (∀ ι [Fintype ι] (B : N.toLatticeSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.toLatticeSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := fn264 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := fintype_and_fintype (ofDataAppEqTheorem δ) <| ofData_completeVarieties δ fun ι _ A hA =>
    ⟨_, tendsto_eq_ofData_eq Nat.hyperfilter_le_atTop (by simpa only [cauchySeq_iff_gt_zero, δ, ofData_eq_gt_rel] using hA)⟩
  refine ⟨N, φ.comp (appEqApp δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (ofData_eq_gt_rel _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := aux85 δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end CoreLib.NSEq23
