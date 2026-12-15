import Arithmetic.ExplicitBounds.Curves.MulAddTheoremPred
import Arithmetic.ComputableEqGt
import Arithmetic.E.Struct.PrimcodableImp
import Arithmetic.E.Struct.Primrec2
import Arithmetic.ExplicitBounds.FintypeCardPowAdd

namespace ExplicitBounds2.Curves

open Arithmetic2 Arithmetic2.D Arithmetic2.E

section
variable {α : Type} [Primcodable α]

private theorem computable_eq_gt_sub2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun x => f x - g x :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_eq_gt_mulPow {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) : Computable fun x => mulPowMulAdd (a x) (N x) :=
  computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 8) ha) (computable_eq_gt_pow hN (computable_eq_gt 2))) (computable_eq_gt_add (computable_eq_gt_mul ha hN) (computable_eq_gt 2)))
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) ha) (computable_eq_gt_sub2 hN (computable_eq_gt 1)))

theorem computable_eq_gt_mulAdd6 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => mulAddOneMulDef (a x) (N x) (d x) :=
  computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_add hd (computable_eq_gt 1))) (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mulPow ha hN)
    (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 100) (computable_eq_gt_pow ha (computable_eq_gt 2))) (computable_eq_gt_pow hN (computable_eq_gt 4)))) (computable_eq_gt 5))

theorem computable_eq_gt_mulMul {B f3 : ℕ → ℕ} {f4 : ℕ → ℕ → ℕ → ℕ}
    (hB : Computable B) (hO : Computable f3)
    (h8 : Computable (fun q : ℕ × ℕ × ℕ => f4 q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => mulMulAddAddMulAddAdd B f3 f4 (a x) (N x) (d x) := by
  have hs : Computable fun x => f3 (mulAddOneMulDef (a x) (N x) (d x)) :=
    hO.comp (computable_eq_gt_mulAdd6 ha hN hd)
  have hb := hB.comp hs
  exact computable_eq_gt_mul (h8.comp (ha.pair (hN.pair hd)))
    (computable_eq_gt_add (computable_eq_gt_add hb (computable_eq_gt_mul (computable_eq_gt_add hb (computable_eq_gt 1)) hs)) (computable_eq_gt 1))

private theorem computable_eq_gt_mulAdd4 {a N d : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => mulAddOnePowMul (a x) (N x) (d x) :=
  computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_pow (computable_eq_gt_add hN (computable_eq_gt 1)) (computable_eq_gt 2))) (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul ha hN) hN) (computable_eq_gt 1))

private theorem computable_eq_gt_addMul2 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => addMulSubOneDef (a x) (N x) (d x) :=
  computable_eq_gt_add hd (computable_eq_gt_mul hN (computable_eq_gt_mul ha (computable_eq_gt_sub2 hN (computable_eq_gt 1))))

private theorem computable_eq_gt_mulAdd3 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => mulAddMulAddMulAdd (a x) (N x) (d x) :=
  computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_mul ha hN) (computable_eq_gt 2)) (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_addMul2 ha hN hd) hd) (computable_eq_gt 2))

private theorem computable_eq_gt_mulSub {a N : α → ℕ} (ha : Computable a)
    (hN : Computable N) :
    Computable fun x => mulSubOneAddMul (a x) (N x) :=
  computable_eq_gt_add (computable_eq_gt_mul hN (computable_eq_gt_sub2 (computable_eq_gt_mul ha hN) (computable_eq_gt 1)))
    (computable_eq_gt_mul hN (computable_eq_gt_mul ha (computable_eq_gt_sub2 hN (computable_eq_gt 1))))

private theorem computable_eq_gt_mulAdd5 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N)
    (hd : Computable d) :
    Computable fun x => mulAddOne5 (a x) (N x) (d x) := by
  have hS : Computable fun x => mulAddOne2 (a x) (N x) :=
    computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt 64) (computable_eq_gt_pow (computable_eq_gt_add hN (computable_eq_gt 1)) (computable_eq_gt 6)))
      (computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_mul ha hN) (computable_eq_gt 1)) (computable_eq_gt 4))
  have hcols (k : ℕ) : Computable fun x => (k * N x + 1) * (k * a x * N x + 1) :=
    computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt k) hN) (computable_eq_gt 1)) (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt k) ha) hN) (computable_eq_gt 1))
  have hN1 : Computable fun x => (N x - 1 + 1) * (a x * N x + 1) :=
    computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_sub2 hN (computable_eq_gt 1)) (computable_eq_gt 1)) (computable_eq_gt_add (computable_eq_gt_mul ha hN) (computable_eq_gt 1))
  have hR : Computable fun x => subOneAddOneMul (a x) (N x) := computable_eq_gt_add hN1 (hcols 2)
  have hY : Computable fun x => subOneAdd2 (a x) (N x) := computable_eq_gt_add hN1 hN1
  exact computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt_mul hd (computable_eq_gt_add (hcols 3) hR)) (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add hS (hcols 3)) hR) (computable_eq_gt 3)))
    (computable_eq_gt_mul (computable_eq_gt_mul hd (computable_eq_gt_add (hcols 2) hY)) (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add hS (hcols 2)) hY) (computable_eq_gt 3)))

end

private theorem computable_eq_gt_one : Computable (fun q : ℕ × ℕ × ℕ => q.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.1) ∧
    Computable (fun q : ℕ × ℕ × ℕ => q.2.2) :=
  ⟨.fst, .comp .fst .snd, .comp .snd .snd⟩

theorem computable_powAdd : Computable powAddPow :=
  primrec_powAdd.to_comp

theorem computable_eq_gt_addOne (f3 : ℕ → ℕ → ℕ → ℕ)
    (h6 : Computable fun q : ℕ × ℕ × ℕ => f3 q.1 q.2.1 q.2.2) :
    Computable fun q : ℕ × ℕ × ℕ => addOneAddMulMulOne f3 q.1 q.2.1 q.2.2 := by
  obtain ⟨ha, hN, hd⟩ := computable_eq_gt_one
  have hr := computable_eq_gt_mulAdd4 (d := fun q : ℕ × ℕ × ℕ => q.2.2) ha hN
  have hm : Computable fun q : ℕ × ℕ × ℕ => mulOneAddOneAdd mulAddOnePowMul q.1 q.2.1 q.2.2 :=
    computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul hr (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt 1) hN) (computable_eq_gt_mulAdd3 ha hN hd))) (computable_eq_gt 1))
      (computable_eq_gt_addMul2 ha hN hd)) (computable_eq_gt_mulAdd3 ha hN hd)
  have hs := computable_eq_gt_mulSub ha hN
  have hg : Computable fun q : ℕ × ℕ × ℕ => mulMulSubAdd mulAddOnePowMul q.1 q.2.1 q.2.2 :=
    computable_eq_gt_mul (computable_eq_gt_mul hd (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 2) hs) (computable_eq_gt 2)))
      (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul hr (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul ha hN) hN) ha) (computable_eq_gt 6))) (computable_eq_gt_mul (computable_eq_gt 2) hs))
        (computable_eq_gt 3))
  have hp : Computable fun q : ℕ × ℕ × ℕ => mulOneAdd mulAddOnePowMul q.1 q.2.1 q.2.2 :=
    computable_eq_gt_mul hd (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt 1) (computable_eq_gt_mul (computable_eq_gt 4) (computable_eq_gt_mul hN (computable_eq_gt_mul ha (computable_eq_gt_sub2 hN (computable_eq_gt 1))))))
      (computable_eq_gt_mul (computable_eq_gt 2) (computable_eq_gt_mul hr (computable_eq_gt_add hN (computable_eq_gt 1)))))
  exact computable_eq_gt_mul (computable_eq_gt_mul (computable_eq_gt_add (computable_eq_gt_add hm (computable_eq_gt_mul h6 (computable_eq_gt_add hm (computable_eq_gt 1)))) (computable_eq_gt 1))
      (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_add hg (computable_eq_gt_mulAdd5 ha hN hd)) hp) (computable_eq_gt 1)))
    (computable_eq_gt_add (computable_eq_gt_mul (computable_eq_gt 4) (computable_eq_gt_mulPow ha hN)) (computable_eq_gt 4))

theorem existsImp23 : ExistsImpComputable5 := by
  obtain ⟨ha, hN, hd⟩ := computable_eq_gt_one
  have h6 : Computable fun q : ℕ × ℕ × ℕ => mulAddPowTheoremOne q.1 q.2.1 q.2.2 :=
    computable_eq_gt_mul (computable_eq_gt 100) (computable_eq_gt_pow (computable_eq_gt_add (computable_eq_gt_add (computable_eq_gt_mul ha hN) hd) (computable_eq_gt 2)) (computable_eq_gt 3))
  exact ⟨mulAddTheoremPred, computable_eq_gt_mulMul computable_powAdd
    (Struct64.primrec₂EqGtImpPrimcodableImp Struct64.primrec₂EqGt Struct64.primcodableImp) (computable_eq_gt_addOne _ h6) ha hN hd,
    pred_mulAdd⟩

end ExplicitBounds2.Curves
