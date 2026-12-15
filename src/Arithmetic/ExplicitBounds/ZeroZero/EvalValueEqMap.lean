import Arithmetic.ExplicitBounds.ZeroZero.ZeroLtDepAndLength
import Arithmetic.ExplicitBounds.ZeroZero.DefEvalMoveRepLe
import Arithmetic.ExplicitBounds.ZeroZero.UpdateEqAbsEqFalseTrue
import Arithmetic.ExplicitBounds.ZeroZero.ZModPowIsUniformEq

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.ZeroZero2
open CoreLib Arithmetic2 Arithmetic2.E
open CoreLib.JetTheory (Term)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem logPlus_eq_log_natAbs (x : ℤ) : Arithmetic2.logPlus x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic2.logPlus]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic2.logPlus, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

private theorem sum_fin_length_eq {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_length_eq F l]
    simp

private theorem mul_le_one_div {A : GlobalSystem} {d : DegreeFn A} {n : ℕ} {K : LevelDefImp d n} {m : ℕ}
    (h : K.LeZeroLt) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.fn171 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sqrtDefEq * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sqrtDefEq * K.J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.le7
      simp [hQ, h0] at this
    · exact h0
  have hσ := h.div_mul_lamDef_le.1
  have isHomogeneousSubOne2 := h.one_le_lamDef
  have tendstoAtTop : 100 * (K.Q : ℝ) ^ 2 ≤ K.J :=
    (h.mul_pow_le_pow2 (by norm_num : 2 < 60)).trans h.le9
  have h6 : (K.Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  have h8 := h.zero_lt24
  have h9 : 57 / 100 * (K.lamDefEq * K.J) ≤ K.sqrtDefEq * K.J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ h8.le
  rw [h6] at tendstoAtTop
  rw [LevelDefImp.eq_lamDef_div_pow, h6, one_div_mul_eq_div, le_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * (K.lamDefEq / (10000 * (m : ℝ) ^ 6) * K.J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * (K.lamDefEq * K.J) := by field_simp; ring
    _ ≤ _ := by nlinarith

private theorem sum_div_mul_sub {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ r3 E ε : ℝ}
    (hσ : 0 < σ) (tendstoAtTop : 0 < J) (x2 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - r3 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤
      ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - r3 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ tendstoAtTop
  have eA : ∑ i, lm i * (g i * σ) * R = σ * J * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at x2
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

theorem PrimesFrameDep.RepStructDep.eval_value_eq_map {A : GlobalSystem} {d : DegreeFn A} (T : Arithmetic2.Problem)
    {K : LevelDefImp d T.n} {a : PrimesFrameDep K T.dep T.τ} (V : a.RepStructDep) (s :
        JetTheory.ZeroZero2)
    (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (h : K.LeZeroLevelDefDef)
    (hyp : NSNumAtomsFoldr.WellFormedLeOne T s m) (hQ : K.Q = 100 * m ^ 3) (hQ' : K.Q ^ 12 ≤ Q')
    (fn94 : ZeroEqZero T Q' K.J a.q y e) (h6 : ∀ r ∈ T.rules, a.ExistsEqZero r.ω) :
    ∃ L : NSNumAtomsFoldr.Imp3 T s m (fun v l => Arithmetic2.logPlus (y v l) / K.J) (35 * m ^ 3)
        (1 / (1200 * (m : ℝ) ^ 6)),
      ∀ x : Term (NSNumAtomsFoldr.StructImpDepBoolZero T), ModularVal.val (x.eval L.value) =
        ModularVal.val ((x.map (G.StructImpGeZero.map fun v : NSNumAtomsFoldr.BoolZeroEq T =>
          fn29 a.q a.imp6 y e v.1)).eval V.moveRepStep) := by
  have hU := h.leZero3
  obtain ⟨hs, -, x3⟩ := zeroLt_dep_and_length (K := K) hyp hQ
  obtain ⟨-, hadm, hz, h8⟩ := le_imp_and_pred T a Q' y e hU hQ' fn94
  obtain ⟨x4, x5⟩ := mul_le_one_div hU hQ
  have hc : 0 < K.sqrtDefEq * K.J := mul_pos hU.zero_lt_sqrtDef hU.zero_lt24
  have hε : 0 ≤ K.fn171 2 * K.J := mul_nonneg (hU.zero_lt27 2).le hU.zero_lt24.le
  set defSumLogStruct : NSNumAtomsFoldr.StructImpDepBoolZero T → G.StructImpGeZero T.dep (T.ι → ℤ) :=
    G.StructImpGeZero.map fun v : NSNumAtomsFoldr.BoolZeroEq T => fn29 a.q a.imp6 y e v.1 with hat
  let pt : Option T.V → T.ι → ℤ := fun o => o.elim 0 (fn29 a.q a.imp6 y e)
  have h9 : ∀ o, a.Pred6 (pt o)
    | none => fun l => by
      simp only [pt, Option.elim, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
    | some v => hadm v
  have h10 : ∀ x : Term (NSNumAtomsFoldr.StructImpDepBoolZero T), A.Struct70 (x.eval
      fun b => V.moveRepStep (defSumLogStruct b)) := by
    intro x
    induction x with
    | atom b => exact GlobalSystem.struct_app _ ((V.rangeStepRep _ _).2 _)
    | sup x x' ih ih' => exact GlobalSystem.struct42 ih ih'
    | inf x x' ih ih' => exact GlobalSystem.struct43 ih ih'
  have h11 : ∀ {b}, NSNumAtomsFoldr.StructImpDepBoolZero.Pred6 T m b → a.PredAndLeOne (defSumLogStruct b) :=
      fun hb => ⟨hadm _, hb.1, hb.2.1⟩
  have h14 : ∀ {x : Term (NSNumAtomsFoldr.StructImpDepBoolZero T)}, x.AllAtoms (NSNumAtomsFoldr.StructImpDepBoolZero.Pred6 T m)
      → (x.map defSumLogStruct).AllAtoms a.PredAndLeOne :=
    fun hx => Term.AllAtoms.aux35 (q' := a.PredAndLeOne) (g := fun b => Term.atom (defSumLogStruct b)) (fun _ hb => h11 hb) hx
  have h15 : ∀ s t β, defSumLogStruct ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := fun s t β => by
    simp only [hat, G.StructImpGeZero.map]
    exact congrArg (fun z => (⟨z, s, t, β⟩ : G.StructImpGeZero T.dep (T.ι → ℤ))) hz
  have h16 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ f.g * s.N * K.sqrtDefEq := fun r hr f hf =>
    mul_nonneg ((x3 r hr).2 f hf).2.1 hU.zero_lt_sqrtDef.le
  have h17 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
      fun r hr f hf hd =>
    ((fn94.field20 r hr).1 f hf).2.1 (Int.natCast_dvd.2 hd)
  refine ⟨{
    carrier := A.M.Sub Unit
    value := fun b => V.moveRepStep (defSumLogStruct b)
    slope := fun o S => a.def3 (pt o) S / (K.sqrtDefEq * K.J)
    field66 := fun S S' => NSGlobalSystemDegree.subLogMulRelInclDef A a.q S S' / (K.sqrtDefEq * K.J)
    field164 := fun r f S S' =>
      NSFinsetPrimesImp.fn209 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sqrtDefEq) S S' /
          (K.sqrtDefEq * K.J)
    termStructImpZero :=
        fun x x' => div_nonneg (NSGlobalSystemDegree.lipschitz2.globalSystem4 A d a.q a.Λ _ _ (h10 x)
          (h10 x')).1 hc.le
    memRulesMem3 := fun r hr f hf S S' => by
      have h1 := (NSFinsetPrimesImp.globalSystem106.1 A (y r.z f.ϖ).natAbs _ S S' (h16 r hr f hf)).2
      rw [div_le_iff₀ hc, logPlus_eq_log_natAbs]
      calc _ ≤ _ := h1
        _ = _ := by field_simp [hU.zero_lt24.ne']
    memRulesMem := fun r hr f hf S S' S'' => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (NSFinsetPrimesImp.globalSystem106.2.1 A _ _ S S' S'' (h16 r hr f hf))
          hc.le
    memRulesMem4 := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((NSGlobalSystemDegree.lipschitz2.fn209 A d a.q _ _ (h10 x)
          (h10 x')).2.1 _ _ S
        (h16 r hr f hf) (h17 r hr f hf)).1 hc.le
    memRulesMemTermStructImp := fun r hr f hf x x' S => by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right ((NSGlobalSystemDegree.lipschitz2.fn209 A d a.q _ _ (h10 x)
          (h10 x')).2.1 _ _ S
        (h16 r hr f hf) (h17 r hr f hf)).2 hc.le
    termStructImpAllAtoms := fun o x hx hw => by
      have h1 := V.def_eval_moveRep_le hU hs (pt o) (x.map defSumLogStruct) (h9 o) (h14 hx)
        (by rw [JetTheory.TransferProp.numAtoms_map_eq_numAtoms, hQ]; omega)
      rw [Term.map_eval_eq_eval_map] at h1
      exact (div_le_iff₀ hc).2 (h1.trans (by linarith))
    termStructImp := fun o x x' => by
      have h1 := div_le_div_of_nonneg_right
        (NSGlobalSystemDegree.lipschitz2.globalSystem4 A d a.q (a.move (pt o) • a.Λ) _ _ (h10 x) (h10
            x')).2 hc.le
      have h4 : 4 / (K.sqrtDefEq * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) := (div_le_iff₀ hc).2 x5
      simp only [add_div] at h1
      simp only [PrimesFrameDep.def3]
      linarith
    predImpAbsSome := fun o b hb hf => by
      have h18 : (defSumLogStruct b).y = pt o ∨ ((defSumLogStruct b).y = 0 ∧ (defSumLogStruct b).s ≤ (defSumLogStruct b).t) ∨
          (pt o = 0 ∧ ExistsImpAbs K a.q a.imp6 (defSumLogStruct b).y) := by
        rcases o with _ | v
        · exact Or.inr (Or.inr ⟨rfl, h8 _ (hb.2.2.2 hf)⟩)
        · rcases (hf : b.y = (v, true) ∨ NSNumAtomsFoldr.StructImpDepBoolZero.Le4 T b) with h1 | ⟨h0, hst⟩
          · left
            change fn29 a.q a.imp6 y e b.y.1 = _
            rw [h1]
            rfl
          · refine Or.inr (Or.inl ⟨?_, hst⟩)
            change fn29 a.q a.imp6 y e b.y.1 = 0
            rw [h0]
            exact hz
      have h1 := V.sub_mul_le_def hU hs (pt o) (defSumLogStruct b) (h9 o) (h11 hb) h18
      rw [le_div_iff₀ hc]
      linarith
    memRulesMem2 := fun r hr f hf => by
      obtain ⟨x6, hg0, x7⟩ := (x3 r hr).2 f hf
      have hpos := ((fn94.field20 r hr).1 f hf).1
      have h1 := V.mul26 h hs (fn29 a.q a.imp6 y e r.z) f.ϖ (y r.z
          f.ϖ).natAbs
        (f.g * s.N) (G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N)
        (fun β => if G.Struct4.eq38 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0) (hadm r.z) x6
        (mul_pos hpos (pow_pos (by exact_mod_cast a.q.2.pos) _))
        (dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _) hg0 x7
        (fun β => by simp only [Finset.mem_singleton])
      have e1 : defSumLogStruct (G.ZeroZero2.imp2 T.dep s (0 : NSNumAtomsFoldr.BoolZeroEq T) {f.ϖ} (f.g +
          r.θ)) =
          ⟨0, fun β => if G.Struct4.eq38 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
            G.o097893 T.dep {f.ϖ} * s.A - r.θ * s.N - f.g * s.N⟩ := by
        change (⟨fn29 a.q a.imp6 y e T.o,
          fun β => if G.Struct4.eq38 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0, 0,
          G.o097893 T.dep {f.ϖ} * s.A - (f.g + r.θ) * s.N⟩ : G.StructImpGeZero T.dep (T.ι →
              ℤ)) = _
        rw [hz]
        congr 1
        ring
      rw [e1, div_le_iff₀ hc]
      exact h1.trans (by linarith)
    liouville := fun r hr x x' hx hx' _ _ hw hβ h19 => by
      obtain ⟨hω, -⟩ := x3 r hr
      have hw' : numAtoms (x.map defSumLogStruct) + numAtoms (x'.map defSumLogStruct) ≤ K.Q := by
        rw [JetTheory.TransferProp.numAtoms_map_eq_numAtoms, JetTheory.TransferProp.numAtoms_map_eq_numAtoms, hQ]
        omega
      have h20 : ∀ l, r.ω l ≠ T.τ l → fn29 a.q a.imp6 y e r.z l = 0 :=
          fun l hl => by
        rcases fn94.wt r hr l with h1 | ⟨-, h0⟩
        · exact absurd h1 hl
        · simp only [fn29, h0, zero_mul]
      have hL := V.subLog_le_mul hU hs (fn29 a.q a.imp6 y e r.z) r.ω (r.γ * s.N)
          (x.map defSumLogStruct)
        (x'.map defSumLogStruct) (hadm r.z) (h6 r hr) hω h20 (h14 hx) (h14 hx') hw'
        (fun β => by rw [Term.map_eval_eq_eval_map, ← h15]; exact hβ β)
        (by rw [Term.map_eval_eq_eval_map, Term.map_eval_eq_eval_map, ← h15]; exact h19)
      rw [Term.map_eval_eq_eval_map, Term.map_eval_eq_eval_map] at hL
      have hcop : Pairwise fun i j : Fin r.pl.length =>
          Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs :=
              by
        intro i j hij
        have x8 := (fn94.field20 r hr).2
        rcases lt_or_gt_of_ne hij with h1 | h1
        · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 x8 i j i.2 j.2 h1)
        · exact Nat.Coprime.symm
            (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 x8 j i j.2 i.2 h1))
      have x2 := (NSGlobalSystemDegree.lipschitz2.fn209 A d a.q _ _ (h10 x) (h10 x')).2.2 (Fin
          r.pl.length)
        (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sqrtDefEq)
        (fun i => h16 r hr _ (List.getElem_mem i.2)) (fun i => h17 r hr _ (List.getElem_mem i.2))
        hcop
      simp only [← logPlus_eq_log_natAbs] at x2
      have key := sum_div_mul_sub (κ := Fin r.pl.length)
          (fun i => Arithmetic2.logPlus (y r.z r.pl[i].ϖ))
        (fun i => NSFinsetPrimesImp.fn209 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sqrtDefEq)
          (x.eval fun b => V.moveRepStep (defSumLogStruct b)) (x'.eval fun b => V.moveRepStep (defSumLogStruct b)))
        (fun i => r.pl[i].g * s.N) hU.zero_lt_sqrtDef hU.zero_lt24
        (R := ModularVal.rel (x.eval fun b => V.moveRepStep (defSumLogStruct b))
          (x'.eval fun b => V.moveRepStep (defSumLogStruct b)))
        x2 hL (ε := 1 / (1200 * (m : ℝ) ^ 6)) (by linarith only [x4, hε])
      rw [← sum_fin_length_eq, ← sum_fin_length_eq]
      exact key }, fun x => congrArg ModularVal.val (Term.map_eval_eq_eval_map V.moveRepStep defSumLogStruct x).symm⟩

end ExplicitBounds2.ZeroZero2
