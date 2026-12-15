import Arithmetic.Assembly.FactPrimeFintype
import Arithmetic.G.FintypeDecidableEqDep

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (Fpbar Struct39 StructLtIsUniform one11 fn216 fn126 numAtoms numAtoms_map_eq_numAtoms)
open CoreLib.JetTheory.Jet (VarT Alg TruncJets intPt wtLE wtLT vanishAt indWt ev mem_wtLE_dep_iff mem_wtLT_dep_iff mem_wtGT_dep_iff)

section Spaces
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem wtLE_dep_fpbar_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ < γ') :
    wtLE p dep (Fpbar p) ω γ ≤ wtLT p dep (Fpbar p) ω γ' :=
  fun _ hQ => mem_wtLT_dep_iff.2 fun a ha => lt_of_le_of_lt (mem_wtLE_dep_iff.1 hQ a ha) h

private theorem wtLT_dep_fpbar_le {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    wtLT p dep (Fpbar p) ω γ ≤ wtLT p dep (Fpbar p) ω γ' :=
  fun _ hQ => mem_wtLT_dep_iff.2 fun a ha => lt_of_lt_of_le (mem_wtLT_dep_iff.1 hQ a ha) h

private theorem vanishAt_dep_fpbar_le {y : JetTheory.Jet.WittPt p ι (Fpbar p)} {ω : ι → ℝ} {θ θ' : ℝ}
    (h : θ' ≤ θ) :
    vanishAt dep (Fpbar p) y ω θ ≤ vanishAt dep (Fpbar p) y ω θ' :=
  fun _ hQ => mem_wtGT_dep_iff.2 fun a ha => lt_of_le_of_lt h (mem_wtGT_dep_iff.1 hQ a ha)

private theorem fpbar_dep_intPt_fpbar {n : ℕ} (h6 : ∀ l, dep l ≤ n) (z : ι → ℤ) :
    ev (Fpbar p) dep (intPt p (Fpbar p) fun l => (((z l : ZMod (p ^ n))).val : ℤ)) =
      ev (Fpbar p) dep (intPt p (Fpbar p) z) :=
  JetTheory.Jet.eq152 fun l =>
    JetTheory.Jet.truncate_intPt_eq_truncate (G.NSAbsEqDep.zMod_pow_modEq_zMOD (h6 l) _)

private theorem absAtom_dep_le_wtLT_dep_fpbar_one [DecidableEq ι] (N N' : ℝ) :
    ∀ x : Term (Constraint ι (ι → ℤ)), absAtomEqGtVanishAt p dep N N' x ≤ wtLT p dep (Fpbar p) 1 N'
  | .atom (.t _ _ _) => inf_le_right
  | .atom (.c _ _) => inf_le_right
  | .sup x _ => inf_le_left.trans (absAtom_dep_le_wtLT_dep_fpbar_one N N' x)
  | .inf x y => sup_le (absAtom_dep_le_wtLT_dep_fpbar_one N N' x) (absAtom_dep_le_wtLT_dep_fpbar_one N N' y)
end Spaces

section CMFieldProperties
variable {ι : Type}

private theorem atomMap_map_absEq_map {V V' : Type} (e : ℝ) (g : V → V') (w : V) (ws : List V)
    (T : Finset ι) (c : ℝ) :
    ((atomMapEq w ws T c).map (absEqGtOneSub e)).map (G.absEqGtAbsEq g) =
      atomMapEq (g w) (ws.map g) T ((1 - e) * c - e) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    simp only [atomMapEq, Term.foldrSupDef, List.map_cons, List.foldr_cons] at ih ⊢
    exact congrArg (Term.sup _) ih

private theorem map_absEq_map_absEq {V : Type} (e : ℝ) (g : V → ι → ℤ) {k : ℕ} {K : Term (Constraint ι V)}
    (hK : K.AllAtoms (Constraint.IsValid k)) : ((K.map (absEqGtOneSub e)).map (G.absEqGtAbsEq g)).AllAtoms Pred6 := by
  have h : (K.map (absEqGtOneSub e)).AllAtoms fun a => Pred6 (G.absEqGtAbsEq g a) :=
    Term.AllAtoms.aux35 (fun a ha => by
      cases a with
      | t z T θ => exact ha.1
      | c ω γ => exact ha.1) hK
  exact Term.AllAtoms.aux35 (fun _ ha => ha) h
end CMFieldProperties

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ModP.ModPSystem p} {n : ℕ} {ζ : NSAbsFinEq.Struct71 W n} {κ : ℝ}
  {X : G.bool dep → ModP.Omega → ZMod (p ^ n)}

private theorem eqGt_eq_map_absEq (d : StructLtIsUniform ζ κ (one11 dep) X) (Y : ImpSubUnit p W.M (one11 dep) κ)
    (hY : Y.toStruct20 = d.geodPt) {s : ZeroZero2} {P : Struct39} {σ : ℝ} (h8 : Nonempty (G.Struct4 dep))
    (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N) {V : Type} (y : V → ι → ℤ)
    (x : Term (Constraint ι V)) :
    G.eqGtDep s ζ X σ y x =
      (x.map (G.absEqGtAbsEq fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))).eval (fn158 Y.toStruct20 P) := by
  unfold G.eqGtDep
  rw [Term.aux_eval_eq_eval, Term.map_eval_eq_eval_map, hY]
  congr 1
  funext a
  cases a with
  | t z T θ => exact G.fintypeDecidable54.aux63 d h8 hA hN hΔ _ T θ
  | c ω γ => exact G.fintypeDecidable54.aux57 d h8 hA hN hΔ ω γ
end Prime

theorem structImp11 : StructImpImpFactPrime3 := by
  intro scale geodPt field17 cells upper lower unit factPrime86 bound ι _ _ dep n c E h8 h6 hc hE
  obtain ⟨x2, x3, x4, x5⟩ := bound ι dep n c E (mulSqrtLog (c * n))
    (Fintype.card (VarT dep)) (transferBound c n E) h8 h6 hc hE rfl rfl rfl
  set b : ℝ := (Fintype.card (VarT dep) : ℝ) with hb
  set a : ℝ := (mulSqrtLog (c * n) : ℝ) with ha
  set F : ℝ := (transferBound c n E : ℝ) with hF
  have h9 : Nonempty (G.Struct4 dep) := ⟨⟨(h8.some, 0), (h6 h8.some).1⟩⟩
  have hb1 : 1 ≤ Fintype.card (VarT dep) := Fintype.card_pos_iff.2 h9
  have h10 : (1 : ℝ) ≤ b := by rw [hb]; exact_mod_cast hb1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (h6 h8.some).1.trans_le (h6 h8.some).2
  have h11 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  set e : ℝ := 1 / (E : ℝ) with he
  have he0 : 0 < e := by positivity
  have h14 : e ≤ 1 / 4 := by rw [he]; exact one_div_le_one_div_of_le (by norm_num) h11
  have h15 : (E : ℝ) = 1 / e := by rw [he, one_div_one_div]
  have hna : 0 < (n : ℝ) * a := by positivity
  let s : ZeroZero2 := ⟨n * a, e / (2 * b), hna, by positivity⟩
  have hsN : s.N = e / (2 * b) / (n * a) := rfl
  have h16 : b ≤ b ^ 3 := le_self_pow₀ h10 (by norm_num)
  have h17 : 3 ≤ (n : ℝ) * a := by nlinarith only [hn1, x2]
  have h18 : (E : ℝ) ≤ (E : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h19 : 0 ≤ b ^ 3 * ((n : ℝ) * a) * (E : ℝ) := by positivity
  have h20 : 5 * b ≤ F := by
    have h22 : (16 : ℝ) ≤ (E : ℝ) ^ 2 := by nlinarith only [h11]
    have h1 := mul_le_mul h17 h22 (by norm_num) hna.le
    have hx := mul_le_mul h16 h1 (by norm_num) (by positivity)
    linarith only [hx, x5, h10]
  have h24 : 1 ≤ F := by linarith
  have h25 : 2 * b * (n * a) ≤ F * e := by
    rw [he, mul_one_div, le_div_iff₀ (by positivity)]
    have x6 :=
      mul_le_mul_of_nonneg_left (mul_le_mul h16 h18 (by positivity) (by positivity)) hna.le
    have h0 : 0 ≤ (n : ℝ) * a * (b * E) := by positivity
    linarith only [x6, h0, x5]
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * a ≤ F
    linarith only [h25, mul_nonneg hna.le (by linarith : 0 ≤ 2 * b - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ F) (by linarith : 0 ≤ 1 - e)]
  · change e / (2 * b) ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  · change e / (2 * b) / (n * a) ≤ 1
    rw [div_le_one hna, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul h17 h10 zero_le_one hna.le, h14]
  · change 1 ≤ F * (e / (2 * b) / (n * a))
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, le_div_iff₀ (by positivity)]
    linarith
  intro p _ _ W ζ σ X V y k hk ex isUniform hσ hp
  have hσ' : ((k : ℝ) + 1) * F ^ 2 ≤ σ := by rw [hF]; exact_mod_cast hσ
  have h26 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h27 : (k : ℝ) * F * F ≤ σ := by linarith only [hσ', sq_nonneg F]
  have h28 : F ≤ k * F * F := by
    have := mul_le_mul h26 (le_mul_of_one_le_left (by linarith) h24 : F ≤ F * F) (by linarith)
      (by linarith)
    linarith only [this]
  have h29 : 5 ≤ σ := by linarith only [h28, h27, h20, h10]
  have h30 : 0 < σ := by linarith
  have h33 : 320 * b ^ 3 * n * a / e ^ 2 ≤ σ := by
    have h34 : e ^ 2 = 1 / (E : ℝ) ^ 2 := by rw [he, div_pow, one_pow]
    rw [h34, div_div_eq_mul_div, div_one]
    linarith only [x5, h28, h27]
  have sizes : Struct23 (Fintype.card (VarT dep)) n a e σ :=
    ⟨hb1, (h6 h8.some).1.trans_le (h6 h8.some).2, ⟨he0, h14⟩, ⟨x2, x3⟩, h33⟩
  set P := fn110 (Fintype.card (VarT dep)) n a e σ with hP
  obtain ⟨h80, -, -, -, -, -, -, x7⟩ := scale _ n a e σ P sizes rfl
  have h35 : (125 : ℝ) ≤ p := by
    have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h29 3
    norm_num at h5
    linarith only [h5, hp]
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h35
  have h36 : ∀ l, dep l ≤ n := fun l => (h6 l).2
  have lt : ∀ β : VarT dep, one11 dep β < n := fun β => lt_of_lt_of_le β.2 (h6 β.1.1).2
  obtain ⟨zero5⟩ := ex.blocks (one11 dep) X lt isUniform
  let d : StructLtIsUniform ζ (σ ^ 2) (one11 dep) X := ⟨ex, lt, isUniform, zero5⟩
  obtain ⟨Y, hY⟩ := geodPt p W n ζ (σ ^ 2) (VarT dep) (one11 dep) X d
  obtain ⟨x8, x9⟩ := d.nonempty_wittPt_geodPt hp2
  obtain ⟨D, ⟨wd⟩, hD⟩ :=
    (x9.and (field17 p (VarT dep) (one11 dep) W.M (σ ^ 2) Y.toStruct20 P x8 (1 / (4 * σ))
      (by positivity))).exists
  obtain ⟨M⟩ := hD (by rw [hY]; exact wd)
  obtain ⟨π, x10, hdist, hcell⟩ := cells p ι dep
  have h37 : 0 ≤ P.R + P.Δ := by
    have hR : P.R = σ ^ 2 := rfl
    rw [hR]
    linarith only [sq_nonneg σ, h80, h10]
  obtain ⟨Z⟩ := hcell W.M (σ ^ 2) Y.toStruct20 P D (1 / (4 * σ)) h37 (x7.trans_le hp) M
  let S : DepthZeroLt p dep n a e σ := ⟨h6, sizes, hp, W.M, Y, x10, ⟨π, hdist⟩, Z⟩
  have h38 : P.A = s.A * σ := rfl
  have hPN : P.N = s.N * σ := rfl
  have h39 : P.Δ = s.ε * P.N := rfl
  have h40 : 0 < P.N := by rw [hPN]; exact mul_pos s.zero_lt20 h30
  have h41 := eqGt_eq_map_absEq d Y hY h9 h38 hPN h39 y
  have hF0 : 0 ≤ F := by linarith
  refine ⟨fun _ _ => mul_nonneg hF0 (ModularVal.zero_le_rel _ _), fun _ _ _ => ?_,
    fun _ _ _ => ?_, ?_, ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ModularVal.rel_le_rel_add_rel _ _ _) hF0
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ModularVal.rel_le_rel_add_rel4 _ _ _) hF0
  · intro z w ws T T' a' c' hT hTT' hyp
    rw [h41, h41, atomMap_map_absEq_map]
    have key := upper p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ))
      (fun l => (((y w l : ZMod (p ^ n))).val : ℤ))
      (ws.map fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
      T T' ((1 - e) * (c' - a') - e) ((1 - e) * a' - e) hT hTT' (fun Q hQ fn94 => ?_)
    · rw [show (1 - e) * (c' - a') - e + ((1 - e) * a' - e) + e = (1 - e) * c' - e by ring] at key
      calc F * ModularVal.rel _ _ ≤ F * (5 * b / σ) := mul_le_mul_of_nonneg_left key hF0
        _ ≤ 1 / k := by
          rw [mul_div_assoc', div_le_div_iff₀ h30 (by positivity)]
          have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h20 hF0)
            (by linarith : (0 : ℝ) ≤ k)
          linarith only [h5, h27]
    · have hQ' : Q ∈ wtLT p dep (Fpbar p) 1 ((1 + 3 * e) * ((1 - e) * (s.N * σ))) := by
        refine wtLT_dep_fpbar_le ?_ hQ
        rw [← hPN]
        linarith only [mul_nonneg (mul_nonneg he0.le h40.le) (by linarith : 0 ≤ 1 - 3 * e)]
      have h0 := hyp Q hQ' fun v hv' => by
        refine vanishAt_dep_fpbar_le (θ := ((1 - e) * (c' - a') - e) * P.N) ?_ ?_
        · rw [← hPN]
          linarith only [mul_nonneg (mul_nonneg he0.le h40.le) (by linarith : 0 ≤ 1 - 2 * e)]
        · rw [G.fintypeDecidable54.dep2 h36]
          refine fn94 _ ?_
          rcases List.mem_cons.1 hv' with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)
      rw [← fpbar_dep_intPt_fpbar h36] at h0
      exact h0
  · intro z T a' K Q hT ha' hK hwK hQ hA
    rw [h41, h41]
    have hx : e ≤ (1 - e) * a' - e := by
      linarith only [mul_nonneg (by linarith : 0 ≤ 1 - e) (by linarith : 0 ≤ a' - 3 * e),
        mul_nonneg he0.le (by linarith : 0 ≤ 1 - 3 * e)]
    have key := lower p ι dep n a e σ S (fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) T
      ((1 - e) * a' - e)
      ((K.map (absEqGtOneSub e)).map (G.absEqGtAbsEq fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))) hT hx
      (map_absEq_map_absEq e _ hK) (fun G' hG' => ?_)
    · set K' := (K.map (absEqGtOneSub e)).map (G.absEqGtAbsEq fun v l => (((y v l : ZMod (p ^ n))).val : ℤ))
        with hK'
      have hw : (numAtoms K' : ℝ) ≤ k := by
        rw [hK', numAtoms_map_eq_numAtoms, numAtoms_map_eq_numAtoms]
        exact_mod_cast hwK
      have h42 : F * ((numAtoms K' + 1) * (5 * b / σ)) ≤ 1 := by
        rw [← mul_div_assoc, mul_div_assoc', div_le_one h30]
        have h1 : ((numAtoms K' : ℝ) + 1) * (5 * b) ≤ ((k : ℝ) + 1) * F :=
          mul_le_mul (by linarith) h20 (by positivity) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left h1 hF0, hσ']
      calc (1 : ℝ) ≤ F * prodVarTExp dep n a e - F * ((numAtoms K' + 1) * (5 * b / σ)) := by linarith
        _ = F * (prodVarTExp dep n a e - (numAtoms K' + 1) * (5 * b / σ)) := by ring
        _ ≤ F * ModularVal.rel _ _ := mul_le_mul_of_nonneg_left key hF0
    · have hQ' :
          ev (Fpbar p) dep (intPt p (Fpbar p) fun l => (((y z l : ZMod (p ^ n))).val : ℤ)) Q ≠ 0 := by
        rw [fpbar_dep_intPt_fpbar h36]
        exact hQ
      obtain ⟨H, hH, hGH⟩ := unit p ι dep _ Q G' (2 * e * P.N) hQ'
      obtain ⟨h, hmem⟩ := hA H (wtLE_dep_fpbar_le (by
        rw [← hPN]
        linarith only [mul_pos (mul_pos he0 h40) (show 0 < 1 - 3 * e by linarith)]) hH)
      have hFH := factPrime86 p ι V dep (s.N * σ) e y
        (fun v l => (((y v l : ZMod (p ^ n))).val : ℤ)) K
        (fun v l => (G.NSAbsEqDep.zMod_pow_modEq_zMOD (h6 l).2 _).symm) ⟨Q * H, h⟩ hmem
      rw [show G' = Q * H + (G' - Q * H) by ring]
      exact Submodule.add_mem_sup hFH ⟨hGH, Submodule.sub_mem _ hG' (absAtom_dep_le_wtLT_dep_fpbar_one _ _ _ hFH)⟩

end Arithmetic2.Assembly
