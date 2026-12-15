module

public import Arithmetic.CoreLib.ModP.TheoremCarrierEqOne
public import Arithmetic.CoreLib.ModP.SignEqTow067741One

@[expose] public section

noncomputable section
namespace CoreLib.ModP
open LatticeSystem ProjLine Matrix
variable {K : Type} [Field K] {M : FinSystem.{0} K} {O : M.Sub Unit}

namespace ImpIdemMulEqNe
variable (G : ImpIdemMulEqNe M) (h : ∀ i, Stab (G.π i) O)

def fn147 : ImpIdemMulEqNe (ProjLine.fn148 ⊤ O le_top) where
  π i := theoremCarrierEqOne O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  neImpImp i j hij := by rw [← map_mul, ← map_zero (theoremCarrierEqOne O)]; exact congrArg _ (Subtype.ext (G.neImpImp i j hij))
  total := by simp only [mapEnd_theoremCarrier_eq_top, ← top_le_top_unit_iSup, G.total, top_unit_top_eq_top]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (FinSystem.zero_le_dimOf _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [mapEnd_theoremCarrier_eq_top]; exact dimOf_top_le_top_unit _) (sq_nonneg _)

theorem eq_theoremCarrier (i : ℤ) : (G.fn147 h).π i = theoremCarrierEqOne O ⟨G.π i, h i⟩ := rfl

theorem iSup_eq_top_le_top (i : ℤ) : (G.fn147 h).iSupGeDef i = eq52 ⊤ O le_top Unit (G.iSupGeDef i) := by
  simp only [iSupGeDef, eq_theoremCarrier, mapEnd_theoremCarrier_eq_top, top_le_top_unit_iSup]

theorem ltLt_eq_top_le_top (i : ℤ) : (G.fn147 h).ltLt i = eq52 ⊤ O le_top Unit (G.ltLt i) := by
  simp only [ltLt, eq_theoremCarrier, mapEnd_theoremCarrier_eq_top, top_le_top_unit_iSup]

theorem theoremCarrier_aux_eq_aux (φ : ℤ → K) (hφ : Stab (G.aux43 φ) O) : theoremCarrierEqOne O ⟨G.aux43 φ, hφ⟩ = (G.fn147 h).aux43 φ := by
  refine (G.fn147 h).eq309 fun i => ?_
  rw [aux_mul_eq_smul, eq_theoremCarrier, ← map_mul, ← map_smul]
  exact congrArg _ (Subtype.ext (G.aux_mul_eq_smul φ i))

theorem pred59 {n : ℕ} (h₁ : G.iSupGeDef n ≤ O) (h₂ : G.ltLt (-n) ≤ O) : (G.fn147 h).Pred23 n := by
  rintro i (hi | hi)
  · exact theoremCarrier_eq_zero ((G.mapEnd_le3 (s := Set.Iio _) hi).trans h₂)
  · exact theoremCarrier_eq_zero ((G.mapEnd_le3 (s := Set.Ici _) hi).trans h₁)
end ImpIdemMulEqNe

namespace ImpIdem
variable {S : ImpIdem M} {T : M.Sub Unit}

theorem Pred.stab4 (h : S.Pred T) (α : K) : Stab (S.u α) T := S.signEq_tow067741_one.fn26 h.1 (fun l => (h.2 l).1) α

theorem Pred.stab5 (h : S.Pred T) (β : K) : Stab (S.v β) T := S.signEq_tow067741_sub_one.fn26 h.1 (fun l => (h.2 l).2) β

def fn147 (S : ImpIdem M) (h : S.Pred O) : ImpIdem (ProjLine.fn148 ⊤ O le_top) where
  toImpIdemMulEqNe := S.toImpIdemMulEqNe.fn147 h.1
  U l := theoremCarrierEqOne O ⟨S.U l, (h.2 l).1⟩
  V l := theoremCarrierEqOne O ⟨S.V l, (h.2 l).2⟩
  u α := theoremCarrierEqOne O ⟨S.u α, h.stab4 α⟩
  v β := theoremCarrierEqOne O ⟨S.v β, h.stab5 β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  zeroEqOne2 := (congrArg _ (Subtype.ext S.zeroEqOne2)).trans (map_one _)
  mulEqMul i l := by
    simp only [ImpIdemMulEqNe.eq_theoremCarrier, ← map_mul]
    exact congrArg _ (Subtype.ext (S.mulEqMul i l))
  addMulEqMul i l := by
    simp only [ImpIdemMulEqNe.eq_theoremCarrier, ← map_mul]
    exact congrArg _ (Subtype.ext (S.addMulEqMul i l))
  mulAddEq α i l := by
    simp only [ImpIdemMulEqNe.eq_theoremCarrier, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.mulAddEq α i l))
  ltImpMulEqZero α i j hij := by
    simp only [ImpIdemMulEqNe.eq_theoremCarrier, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.ltImpMulEqZero α i j hij))).trans (map_zero _)
  addMulEq β i l := by
    simp only [ImpIdemMulEqNe.eq_theoremCarrier, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.addMulEq β i l))
  ltImpMul β i j hij := by
    simp only [ImpIdemMulEqNe.eq_theoremCarrier, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.ltImpMul β i j hij))).trans (map_zero _)
  addEqMul3 α β := (congrArg _ (Subtype.ext (S.addEqMul3 α β))).trans (map_mul _ _ _)
  addEqMul2 α β := (congrArg _ (Subtype.ext (S.addEqMul2 α β))).trans (map_mul _ _ _)
  join i := by
    rw [ImpIdemMulEqNe.iSup_eq_top_le_top, ImpIdemMulEqNe.ltLt_eq_top_le_top, top_le_top_unit_mapEnd, top_le_top_unit_mapEnd]
    exact congrArg _ (S.join i)

theorem Pred.fn147 (h : S.Pred O) (hT : S.Pred T) : (S.fn147 h).Pred (eq52 ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.inclOf (hT.1 i), fun l => ⟨Stab.inclOf (hT.2 l).1, Stab.inclOf (hT.2 l).2⟩⟩
end ImpIdem

namespace SpecialLinearGroupFinImp
variable (S : SpecialLinearGroupFinImp M) (h : S.Pred O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def coeHomCompCodRestrict : SpecialLinearGroup (Fin 2) K →* carrierEqAbsStabMul_mem' O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (carrierEqAbsStabMul_mem' O) hρ

def fn147 : SpecialLinearGroupFinImp (ProjLine.fn148 ⊤ O le_top) where
  toImpIdem := S.toImpIdem.fn147 h
  ρ := ((theoremCarrierEqOne O).toRingHom.toMonoidHom.comp (S.coeHomCompCodRestrict hρ)).toHomUnits
  oneZeroOneEq2 α := congrArg (theoremCarrierEqOne O) (Subtype.ext (S.oneZeroOneEq2 α))
  oneZeroOneEq β := congrArg (theoremCarrierEqOne O) (Subtype.ext (S.oneZeroOneEq β))
  invZeroOneEq t := (congrArg (theoremCarrierEqOne O) (Subtype.ext (S.invZeroOneEq t))).trans
    (S.toImpIdemMulEqNe.theoremCarrier_aux_eq_aux h.1 _ (S.invZeroOneEq t ▸ hρ (invZeroDet_fin_two t)))

theorem defMul_eq_theoremSub_top (s : OnePoint K) : (S.fn147 h hρ).defMulAddField s = theoremSubUnit ⊤ O le_top (S.defMulAddField s) := by
  refine RFiltration.ext (funext fun a => ?_)
  rw [defMulAddField, theoremCarrier_step_eq_step, theoremSubUnit, AntiAntitoneStep.step_eq_step13, defMulAddField, theoremCarrier_step_eq_step]
  exact (congrArg _ (S.toImpIdemMulEqNe.iSup_eq_top_le_top h.1 _)).trans (top_le_top_unit_mapEnd (S.coeHomCompCodRestrict hρ (elimZeroSub s)) _)
end SpecialLinearGroupFinImp
end CoreLib.ModP
