import Arithmetic.ExplicitBounds.CountingFieldsBounds.TowerConst
import Arithmetic.ExplicitBounds.CountingFieldsBounds.CountsFiveExponentials3
import Arithmetic.ExplicitBounds.NSAddCardAdd.MvPolynomial2

namespace ExplicitBounds2.CountingFieldsBounds2.TowerConstants2

theorem computable₂_fiveExponentialsConstant2 : Computable₂ fiveExponentialsConstant2 :=
  ((primrec_tower2 5).comp (Primrec.nat_mul.comp
    (NSZeroLtImp.primrec₂_eq_gt_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (NSZeroLtImp.primrec₂_eq_gt_pow.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (NSZeroLtImp.primrec₂_eq_gt_pow.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem allCountsWith2_towerConst2_3 (fn84 : NS393.NSAddLePow.ZeroLtImpLePow) :
    CountingFieldsBounds2.AllCountsWith2 towerConst2 :=
  allCountsWith2_towerConst2 NSAddCardAdd.mvPolynomial12 fn84

theorem countsFiveExponentials2_3 (fn84 : NS393.NSAddLePow.ZeroLtImpLePow) : CountsFiveExponentials2 :=
  countsFiveExponentials2_2 (aux15 NSAddCardAdd.mvPolynomial12) fn242 fn84

end ExplicitBounds2.CountingFieldsBounds2.TowerConstants2
