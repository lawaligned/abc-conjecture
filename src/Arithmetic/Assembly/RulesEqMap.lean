import Arithmetic.Assembly.Transfer

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.Assembly
open CoreLib CoreLib.NSAbsFinEq E
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms numAtoms_map_eq_numAtoms)

section CMFieldProperties
variable {ι V : Type} {e : ℝ}

def eqOneSubMulSub (e : ℝ) (r : Rule ι V) : Rule ι V :=
  { r with
    θ := (1 - e) * r.θ - e
    γ := (1 - e) * r.γ + e
    pl := r.pl.map fun f => ⟨f.ϖ, (1 - e) * f.g, f.P.map (absEqGtOneSub e)⟩ }

theorem eqOne_eq_map_absEq (o : V) (r : Rule ι V) : (eqOneSubMulSub e r).K o = (r.K o).map (absEqGtOneSub e) := by
  unfold Rule.K Term.map
  rw [Term.foldrSup_aux_eq_foldrSup, List.map_map]
  refine congrArg _ ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
  show _ ⊓ Term.atom (Constraint.t o {f.ϖ} ((1 - e) * f.g + ((1 - e) * r.θ - e))) =
    _ ⊓ Term.atom (Constraint.t o {f.ϖ} ((1 - e) * (f.g + r.θ) - e))
  rw [mul_add, add_sub_assoc]
  rfl

theorem zero_le_one_sub {θ k : ℝ} (he : 0 ≤ e) (h6 : e ≤ 1 / 4) (h : 2 * e ≤ θ) (h' : θ ≤ k) :
    0 ≤ (1 - e) * θ - e ∧ (1 - e) * θ - e ≤ k := ⟨by nlinarith, by nlinarith⟩

theorem map_absEq_allAtoms_eq {k : ℕ} {A : Set V} (he : 0 ≤ e) (h6 : e ≤ 1 / 4) (hk : 1 ≤ k) {x : Term (Constraint ι V)}
    (h : x.AllAtoms fun a => a.IsValid k ∧ a.Within A) (h' : x.AllAtoms (AbsEqGt (2 * e))) :
    (x.map (absEqGtOneSub e)).AllAtoms fun a => a.IsValid k ∧ a.Within A := by
  induction x with
  | atom a =>
    cases a with
    | t z T θ => exact ⟨⟨h.1.1, zero_le_one_sub he h6 h' h.1.2.2⟩, h.2⟩
    | c ω γ =>
      have h8 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -⟩ := h
      exact ⟨⟨h₁, h₂, by nlinarith, by nlinarith⟩, trivial⟩
  | sup x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
  | inf x y ih ih' => exact ⟨ih h.1 h'.1, ih' h.2 h'.2⟩
end CMFieldProperties

@[reducible] def rulesEqMap (e : ℝ) (T : Problem) : Problem := { T with rules := T.rules.map (eqOneSubMulSub e) }

variable {T : Problem} {eq45 : T.V → ℝ} {e : ℝ}

theorem rulesEq_wellFormed (wf : T.WellFormed) (he : 0 ≤ e) (h6 : e ≤ 1 / 4) (sp : MemRulesMul T eq45 e) : (rulesEqMap e T).WellFormed := by
  refine ⟨wf.card, wf.ne, wf.dep, wf.tau, wf.zero, ?_, fun r' hr' => ?_⟩
  · refine le_trans (le_of_eq (congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun r _ => ?_)))) wf.size
    exact (congrArg numAtoms (eqOne_eq_map_absEq T.o r)).trans (numAtoms_map_eq_numAtoms _ _)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    obtain ⟨h₁, h₂, h₃⟩ := wf.rule r hr
    obtain ⟨-, -, s₁, s₂⟩ := sp r hr
    refine ⟨⟨h₁.1, zero_le_one_sub he h6 s₁ h₁.2.2⟩, ?_, fun f' hf' => ?_⟩
    · rw [eqOne_eq_map_absEq]
      exact map_absEq_allAtoms_eq he h6 wf.card.2.2 h₂ s₂
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
      exact ⟨(h₃ f hf).1, mul_nonneg (by linarith) (h₃ f hf).2⟩

theorem zeroEq_rulesEq {Q q : ℕ} {J : ℝ} {y : T.V → T.ι → ℤ} {a : T.V → T.ι → ℕ} (h : ZeroEqZero T Q J q y a) :
    ZeroEqZero (rulesEqMap e T) Q J q y a := by
  refine ⟨h.zero, h.adm, h.small, fun r' hr' => ?_, fun r' hr' => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    exact h.wt r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨fun f' hf' => ?_, List.pairwise_map.2 (h.field20 r hr).2⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    exact (h.field20 r hr).1 f hf

theorem memRules_eq_gt_mul {len : Term (Constraint T.ι T.V) → Term (Constraint T.ι T.V) → ℝ} {dp : T.V → T.ι → ℝ} {F η η' : ℝ}
    (he : 0 ≤ e) (h6 : e ≤ 1 / 4) (hF : 0 ≤ F) (hη : F * η ≤ (1 - e) * η')
    (pos : ∀ x x', 0 ≤ F * len (Term.map (absEqGtOneSub e) x) (Term.map (absEqGtOneSub e) x'))
    (h : MemRulesMap (rulesEqMap e T) (fun v => (1 - e) * eq45 v - e) len dp 0 η) :
    MemRulesMap T eq45 (fun x x' => F * len (x.map (absEqGtOneSub e)) (x'.map (absEqGtOneSub e))) dp (2 * e) η' := by
  intro r hr
  have h₀ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  rw [eqOne_eq_map_absEq] at h₀
  have h₁ : ((eqOneSubMulSub e r).pl.map fun f => dp r.z f.ϖ * f.g).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g).sum := by
    rw [← List.sum_map_mul_left]
    exact congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => mul_left_comm _ _ _))
  have h₂ : F * ((eqOneSubMulSub e r).pl.map fun f => dp r.z f.ϖ * f.g * (len ((fn184 eq45 r).map (absEqGtOneSub e)) f.P +
      len ((fn184 eq45 r).map (absEqGtOneSub e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum =
      (1 - e) * (r.pl.map fun f => dp r.z f.ϖ * f.g * (F * len ((fn184 eq45 r).map (absEqGtOneSub e)) (f.P.map (absEqGtOneSub e)) +
        F * len ((fn184 eq45 r).map (absEqGtOneSub e)) (.atom (.t r.z {f.ϖ} ((1 - e) * r.θ - e))))).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine congrArg List.sum ((List.map_map ..).trans (List.map_congr_left fun f _ => ?_))
    simp only [Function.comp]
    ring
  have h₃ := mul_le_mul_of_nonneg_left h₀ hF
  have h₄ := pos (fn184 eq45 r) (r.K T.o)
  change F * ((((eqOneSubMulSub e r).pl.map fun f => dp r.z f.ϖ * f.g).sum - ((1 - e) * r.γ + e) - 0) *
    len ((fn184 eq45 r).map (absEqGtOneSub e)) ((r.K T.o).map (absEqGtOneSub e))) ≤ _ at h₃
  rw [mul_add, h₁, mul_left_comm] at h₃
  refine le_of_mul_le_mul_left (a := 1 - e) ?_ (by linarith)
  rw [mul_add]
  refine le_trans ?_ (h₃.trans (add_le_add h₂.le hη))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) h₄

theorem transferProp : TransferPropTransferBoundImp := by
  intro hD L hL T eq45 c E wf hτ hc hE sp J tendstoAtTop M hM h8
  obtain ⟨s, h9, x2, geZeroInv, sF, field133⟩ := hD T.dep T.n c E wf.ne wf.dep hc hE
  have h10 : 4 ≤ transferBound c T.n E := by
    have pos : 0 < transferBound c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold addOneMulTransferBoundPow at tendstoAtTop ⊢
  generalize transferBound c T.n E = F at *
  have h11 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have h6 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h11
  generalize (1 : ℝ) / E = e at *
  have h14 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h15 : (4 : ℝ) ≤ F := by exact_mod_cast h10
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h16 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have mvPolynomialFinSection : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have h17 : 0 ≤ J := (Nat.cast_nonneg _).trans tendstoAtTop
  obtain ⟨q, hq, x3, x4, hy⟩ := hL (rulesEqMap e T) (fun v => (1 - e) * eq45 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨rulesEq_wellFormed wf he h6 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), h9.trans mvPolynomialFinSection, x2, geZeroInv,
      sF.trans (mul_le_mul_of_nonneg_right mvPolynomialFinSection s.zero_lt20.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact zero_le_one_sub he h6 (sp r hr).1 (sp r hr).2.1)
    tendstoAtTop M hM (h8.trans (mul_le_mul_of_nonneg_right (by linarith) h17))
  refine ⟨q, hq, x3, x4, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, x5, ex, un, h18, x6, rules⟩ := hy y a (zeroEq_rulesEq hV)
  have σ1 : 1 ≤ σ := by linarith
  have h19 := s.zero_lt20
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h18) h19.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) geZeroInv
  refine ⟨p, hp, (1 - e) * (s.N * σ), x5, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h18).trans ((le_self_pow₀ σ1 (by norm_num)).trans x6)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans x6
  · have law := field133 p W ζ σ X y' T.k wf.card.2.2 ex un h18 x6
    refine ⟨_, law, memRules_eq_gt_mul he h6 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h14, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

end Arithmetic2.Assembly
