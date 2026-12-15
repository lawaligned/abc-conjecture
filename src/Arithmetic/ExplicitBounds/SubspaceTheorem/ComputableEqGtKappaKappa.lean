import Arithmetic.ExplicitBounds.SubspaceTheorem.Kappa38Kappa37Def
import Arithmetic.ComputableEqGt
section

noncomputable section
namespace ExplicitBounds2.SubspaceTheorem2
open Arithmetic2 Arithmetic2.Roth2.Subspace2
section Calculus
variable {α : Type} [Primcodable α]

theorem computable_eq_gt_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_eq_gt_div {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem factorial_eq_rec_motive (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_eq_gt_factorial {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (computable_eq_gt_mul (computable_eq_gt_add (Computable.fst.comp Computable.snd) (computable_eq_gt 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorial_eq_rec_motive (f a)).symm

theorem sum_mem_range_eq (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_eq_gt_sum {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (computable_eq_gt_add (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (sum_mem_range_eq (F a) (m a)).symm

theorem computable_eq_gt3 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_eq_gt2 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_eq_gt4 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {f3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ f4 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {f5 f6 : ℕ → ℕ}

theorem computable_eq_gt_kappa37 {α : Type} [Primcodable α]
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => kappa37 f3 C₃ f4 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      f3 ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        f3 ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_eq_gt4 h6
        (computable_eq_gt_div (computable_eq_gt_factorial (hn.comp Computable.fst))
          (computable_eq_gt_mul (computable_eq_gt_factorial Computable.snd)
            (computable_eq_gt_factorial (computable_eq_gt_sub (hn.comp Computable.fst) Computable.snd))))
        (computable_eq_gt_pow (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_eq_gt_sub (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_add (computable_eq_gt_add (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (computable_eq_gt 1))) (computable_eq_gt_add (hs.comp Computable.fst) (computable_eq_gt 1))) (computable_eq_gt 1))
        (hu.comp Computable.fst)
    refine (computable_eq_gt_sum (F := fun a k => f3 ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold kappa37
  exact computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt3 h₃ hn hR hd) (computable_eq_gt3 h8 hn hR hd))
    (computable_eq_gt 1)) (computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add hn hR) (computable_eq_gt 2)) (computable_eq_gt 2))) (computable_eq_gt_add hd (computable_eq_gt 1)))
    (computable_eq_gt_add (computable_eq_gt_factorial hn) (computable_eq_gt 1))) (computable_eq_gt_add hs (computable_eq_gt 1))) (computable_eq_gt_add (computable_eq_gt 1) hsum)

theorem computable_eq_gt_kappaKappa2 {α : Type} [Primcodable α]
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h9 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c3 : Computable f5)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 (n a) (R a) (d a) (t a) := by
  unfold kappa38Kappa37Def kappa38
  have hG := computable_eq_gt_kappa37 h6 h₃ h8 hn hR hd
    (computable_eq_gt_sub (computable_eq_gt_mul (computable_eq_gt_pow hn (computable_eq_gt 2)) (computable_eq_gt_add ht (computable_eq_gt 1))) (computable_eq_gt 1))
    (computable_eq_gt_sub (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_pow hR hn)) (computable_eq_gt_pow hn (computable_eq_gt 2)))
      (computable_eq_gt_add (computable_eq_gt_add hn hR) (computable_eq_gt 1))) (computable_eq_gt_add ht (computable_eq_gt 1))) (computable_eq_gt 1))
  exact computable_eq_gt_add
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 8) (computable_eq_gt_pow hn (computable_eq_gt 2))) (computable_eq_gt_add ht (computable_eq_gt 1)))
      (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt3 h₃ hn hR hd) (computable_eq_gt3 h₇ hn hR hd))
        (c3.comp hd)) (computable_eq_gt 1)) (computable_eq_gt_add (computable_eq_gt3 h9 hn hR hd) (computable_eq_gt 1)))
        (computable_eq_gt_add (computable_eq_gt_add hn hR) (computable_eq_gt 1))) (computable_eq_gt_add hd (computable_eq_gt 1))) (computable_eq_gt_add (computable_eq_gt_pow hR hn) (computable_eq_gt 1))))
      (computable_eq_gt_add hG (computable_eq_gt 1)))
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_pow (computable_eq_gt 4) hn) hn) (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt3 h9 hn hR hd)) hn)
        (computable_eq_gt 1)))

theorem computable_eq_gt_factorialMul {α : Type} [Primcodable α]
    (h6 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h8 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h9 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c3 : Computable f5)
    (c5 : Computable f6) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => factorialMulKappaKappaTheorem f3 C₃ f4 C₇ Cₛ f5 f6 (n a) (R a) (d a) (t a) := by
  unfold factorialMulKappaKappaTheorem factorialMulAdd
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computable_eq_gt_kappaKappa2 h6 h₃ h8 h₇ h9 c3 (hn.comp Computable.fst)
        (computable_eq_gt_mul (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computable_eq_gt_sum (F := fun a e => kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 (n a) (R a * e) e (t a))
      (computable_eq_gt_add (computable_eq_gt_factorial hd) (computable_eq_gt 1)) hF
  exact computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_factorial hd) (computable_eq_gt_add (c5.comp hd) (computable_eq_gt 1))) hsum)
    (computable_eq_gt_factorial hd)) (computable_eq_gt 1)

theorem existsImp24
    (h10 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h11 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h14 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h15 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c4 : Computable f5)
    (hH : LeImpField3 f3) (i1 : ImpLeImpImp3) (i2 : ImpFieldNumberImp3) (h₁ :
        FieldNumberFieldFin3) (h₃ : FieldNumberFieldFinrank21 C₃)
    (h₄ : FieldNumberFieldFinrank15 f4) (hCB : CommRingMatrixFin) (f7 : FieldAbsoluteValueMatrix2) (f8 :
        FieldAbsoluteValueAdd)
    (f9 : FieldNumberFieldLt) (h₇ : FieldNumberFieldFinrank13 C₇) (f10 : FieldNumberFieldFin9) (hN :
        FieldNumberFieldSubmoduleFinImp) (hS : FieldNumberFieldFinrank6 Cₛ)
    (hP : FieldNumberFieldFinrank11 f5) : ExistsImpComputable3 :=
  ⟨fun p => kappa38Kappa37Def f3 C₃ f4 C₇ Cₛ f5 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_eq_gt_kappaKappa2 h10 c₃ h11 h14 h15 c4 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    leImp_kappaKappa hH i1 i2 h₁ h₃ h₄ hCB f7 f8 f9 h₇ f10 hN hS hP⟩

theorem existsImp30
    (h10 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => f3 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h11 : Computable fun p : ℕ × ℕ × ℕ => f4 p.1 p.2.1 p.2.2)
    (h14 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h15 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (c4 : Computable f5)
    (c5 : Computable f6)
    (hH : LeImpField3 f3) (i1 : ImpLeImpImp3) (i2 : ImpFieldNumberImp3) (h₁ :
        FieldNumberFieldFin3) (h₃ : FieldNumberFieldFinrank21 C₃)
    (h₄ : FieldNumberFieldFinrank15 f4) (hCB : CommRingMatrixFin) (f7 : FieldAbsoluteValueMatrix2) (f8 :
        FieldAbsoluteValueAdd)
    (f9 : FieldNumberFieldLt) (h₇ : FieldNumberFieldFinrank13 C₇) (f10 : FieldNumberFieldFin9) (hN :
        FieldNumberFieldSubmoduleFinImp) (hS : FieldNumberFieldFinrank6 Cₛ)
    (hP : FieldNumberFieldFinrank11 f5) (hQ : ImpLeImpImpFieldNumberImp) (hG : FieldNumberFieldFinrank5 f6) (hB :
        FieldNumberFieldFieldNumberFieldRingHom)
    (hGH : FieldNumberFieldEquiv) (hT : FieldNumberFieldFinImpFin) : ExistsImpComputable12 :=
  ⟨fun p => factorialMulKappaKappaTheorem f3 C₃ f4 C₇ Cₛ f5 f6 p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_eq_gt_factorialMul h10 c₃ h11 h14 h15 c4 c5 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    leImp_factorialMul hH i1 i2 h₁ h₃ h₄ hCB f7 f8 f9 h₇ f10 hN hS hP hQ hG hB hGH hT⟩

end ExplicitBounds2.SubspaceTheorem2
