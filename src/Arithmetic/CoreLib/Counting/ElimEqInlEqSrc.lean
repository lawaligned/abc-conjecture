module

public import Arithmetic.CoreLib.Counting.FinAbbrevEq

@[expose] public section

namespace CoreLib.Counting
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma eq_of_impExists_oneLt3 {J N T V : Type} (nm : J → Option N) (eqGtInlLemmaImp : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {OneLtOne : J → F} {tg : J → T} {fn255 : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → OneLtOne i = indic (eqGtInlLemmaImp i))
    (h6 : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (eqGtInlLemmaImp i ↔ eqGtInlLemmaImp k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (eqGtInlLemmaImp k ↔ ¬ eqGtInlLemmaImp i))
    (h8 : ∀ i n, nm i = some n → ¬ eqGtInlLemmaImp i → fn255 i = val n) :
    ImpExistsAnd ac OneLtOne tg fn255 ↔ ∀ i n, nm i = some n → eqGtInlLemmaImp i → fn255 i = val n := by
  have statement_eq : ∀ i k n, nm i = some n → ac k → tg i = tg k → nm k = some n := fun i k n hi hk e => by
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
    rw [h6 i n hi, h6 k m hm] at e
    rw [hm, hcd e]
  have act : ∀ i n, nm i = some n → ac i := fun i n hi => (hac i).2 (by simp [hi])
  constructor
  · intro h i n hi li
    obtain ⟨j, x2, e, r, v, -⟩ := h i (act i n hi)
    have hj := statement_eq i j n hi x2 e
    rw [hro i n hi, hro j n hj] at r
    exact v.trans (h8 j n hj fun h9 => r (indic_eq_indic (iff_of_true li h9)))
  · intro h i x3
    have all : ∀ k n, nm k = some n → fn255 k = val n := fun k n hk => by
      by_cases h10 : eqGtInlLemmaImp k
      exacts [h k n hk h10, h8 k n hk h10]
    obtain ⟨n, hi⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 x3)
    obtain ⟨j, hj, h9⟩ := hex i n hi
    refine ⟨j, act j n hj, by rw [h6 i n hi, h6 j n hj], ?_, by rw [all i n hi, all j n hj], fun k x4 e => ?_⟩
    · rw [hro i n hi, hro j n hj]
      by_cases li : eqGtInlLemmaImp i <;> simp [h9, li]
    · have hk := statement_eq i k n hi x4 e
      by_cases h10 : eqGtInlLemmaImp k ↔ eqGtInlLemmaImp i
      · exact .inl (huniq k i n hk hi h10)
      · exact .inr (huniq k j n hk hj (by tauto))

lemma one_eq_one_eq {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    one3 (fun _ => 1) ν v (ν j) = v j := by
  simp only [one3, true_and, hν.eq_iff, sum_indic_eq_mul_eq2]

lemma Struct67.injective15 (𝓛 : Struct67) : 𝓛.eqEq10.Injective := fun n m h =>
  Prod.ext (funext fun t => congrFun h (.inl t)) (𝓛.cn.injective (funext fun t => congrFun h (.inr t)))

namespace ImpSrcImp
variable {𝓛 : Struct67} {p : ImpSrcImp 𝓛}

lemma existsSrc_eq_some_iff (hp : p.IsValid) {n : 𝓛.bool} {c : Fin (𝓛.H + 1)} :
    p.existsSrcOne n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold existsSrcOne
  constructor
  · intro h
    split_ifs at h with hn
    obtain rfl := Option.some.inj h
    exact ⟨_, _, _, hn.choose_spec⟩
  · rintro ⟨g, k, s, h⟩
    have hn : ∃ s : 𝓛.boolCubeFinAdd × 𝓛.fn290, p.src s.1 s.2 = some n := ⟨((g, c, k), s), h⟩
    rw [dite_eq_left hn, (hp.1 n _ _ _ _ hn.choose_spec h).1]

lemma encode_eq_iff_existsSrc (hp : p.IsValid) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BoolCube 𝓛.T × 𝓛.finAddOneFinAbbrev) (c : Fin (𝓛.H + 1)) :
    encode (p.fn68 o) = c ↔ p.existsSrcOne (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [fn68, hd, Option.elim_some, encode_invFun_eq_prj (d.2.trans_le hb), Option.some_inj, Fin.val_inj]

structure Struct33 (p : ImpSrcImp 𝓛) : Prop where
  inj : (𝓛.ψ p.fn68).Injective
  cell : ∀ o g q, 𝓛.ψ p.fn68 o = (g, .inl q) → p.existsSrcOne (o.1, .inl o.2) = some q.1

lemma struct66 (hp : p.IsValid) (hψ : 𝓛.FinAddOneAbsEncode) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.Struct33 := by
  obtain ⟨h1, h2⟩ := hψ p.fn68 (fun c => by simpa only [encode_eq_iff_existsSrc hp hb] using hp.2.2.2.2 c) fun o => by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
    rw [(encode_eq_iff_existsSrc hp hb o d).2 hd]
    exact d.2
  exact ⟨h1, fun o g q h => (encode_eq_iff_existsSrc hp hb o q.1).1 (h2 o g q h)⟩

variable {c : Fin (𝓛.H + 1)} {g : BoolCube 𝓛.T} {n : 𝓛.bool}

lemma elimEq_inl_eq_src {s : 𝓛.fn293 × 𝓛.fn290} : p.elimEqGt14 c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma elimEq_inr_inl_eq (hψ : p.Struct33) {q : Fin 𝓛.π} : p.elimEqGt14 c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.fn68 o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [elimEqGt14, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec, Option.some.inj e⟩, fun ⟨o, ho, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, _⟩ => h ⟨o, ho⟩

lemma elimEq_inr_inl_eq_some_iff_exists (hψ : p.Struct33) {r : Fin 𝓛.field70} : p.elimEqGt14 c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.fn68 o = (g, .inr r) ∧ p.existsSrcOne (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [elimEqGt14, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · refine ⟨fun e => ⟨_, h.choose_spec.1, h.choose_spec.2, Option.some.inj e⟩, fun ⟨o, ho, _, e⟩ => ?_⟩
    rw [hψ.inj (h.choose_spec.1.trans ho.symm), e]
  · exact iff_of_false nofun fun ⟨o, ho, hc, _⟩ => h ⟨o, ho, hc⟩

lemma elimEq_inr_eq_some {u : Fin 𝓛.field99 × Bool ⊕ Fin 𝓛.field65} : p.elimEqGt14 c g (.inr (.inr (.inr u))) = some n ↔
    p.existsSrcOne (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [elimEqGt14, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def eqOne2 (p : ImpSrcImp 𝓛) (n : 𝓛.bool) : BoolCube 𝓛.T × 𝓛.abbrev2 :=
  n.2.elim (fun q => ((𝓛.ψ p.fn68 (n.1, q)).1, .inr ((𝓛.ψ p.fn68 (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma not_eqOne_isLeft : ¬ (p.eqOne2 n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [eqOne2]

lemma elimEq_one_eq_some (hψ : p.Struct33) {i : BoolCube 𝓛.T × 𝓛.abbrev2} (hi : ¬ i.2.isLeft) :
    p.elimEqGt14 c i.1 i.2 = some n ↔ i = p.eqOne2 n ∧ p.existsSrcOne n = some c := by
  constructor
  · obtain ⟨g, s | q | r | u⟩ := i
    · simp at hi
    · intro h
      obtain ⟨o, ho, rfl⟩ := (elimEq_inr_inl_eq hψ).1 h
      exact ⟨by simp [eqOne2, ho], hψ.cell o g _ ho⟩
    · intro h
      obtain ⟨o, ho, hc, rfl⟩ := (elimEq_inr_inl_eq_some_iff_exists hψ).1 h
      exact ⟨by simp [eqOne2, ho], hc⟩
    · intro h
      obtain ⟨hc, rfl⟩ := elimEq_inr_eq_some.1 h
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, q | u⟩ := n
    · rcases ho : 𝓛.ψ p.fn68 (g, q) with ⟨g', ⟨d, q'⟩ | r⟩ <;> simp only [eqOne2, Sum.elim_inl, ho]
      · obtain rfl : d = c := Option.some.inj ((hψ.cell _ _ _ ho).symm.trans hc)
        exact (elimEq_inr_inl_eq hψ).2 ⟨_, ho, rfl⟩
      · exact (elimEq_inr_inl_eq_some_iff_exists hψ).2 ⟨_, ho, hc, rfl⟩
    · exact elimEq_inr_eq_some.2 ⟨hc, rfl⟩

lemma eq568 (hp : p.IsValid) (hψ : p.Struct33) (i k : BoolCube 𝓛.T × 𝓛.abbrev2) (hi : p.elimEqGt14 c i.1 i.2 = some n)
    (hk : p.elimEqGt14 c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    obtain ⟨g', s' | u⟩ := k
    swap; · simp at e
    obtain ⟨e1, e2⟩ := hp.1 n _ _ _ _ hi hk
    simp only [Prod.mk.injEq, true_and] at e1
    exact Prod.ext e1.1 (congrArg Sum.inl (Prod.ext e1.2 e2))
  · exact ((elimEq_one_eq_some hψ li).1 hi).1.trans ((elimEq_one_eq_some hψ (mt e.2 li)).1 hk).1.symm

lemma elimEq_one_eq_some_and_isLeft_iff (hp : p.IsValid) (hψ : p.Struct33) (i : BoolCube 𝓛.T × 𝓛.abbrev2) (hi : p.elimEqGt14 c i.1 i.2 = some n) :
    ∃ k : BoolCube 𝓛.T × 𝓛.abbrev2, p.elimEqGt14 c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases li : i.2.isLeft
  · obtain ⟨g, s | u⟩ := i
    swap; · simp at li
    refine ⟨p.eqOne2 n, (elimEq_one_eq_some hψ not_eqOne_isLeft).2 ⟨rfl, (existsSrc_eq_some_iff hp).2 ⟨_, _, _, hi⟩⟩, ?_⟩
    exact iff_of_false not_eqOne_isLeft (not_not.2 li)
  · obtain ⟨g, k, s, h⟩ := (existsSrc_eq_some_iff hp).1 ((elimEq_one_eq_some hψ li).1 hi).2
    exact ⟨(g, .inl (k, s)), h, iff_of_true rfl li⟩
end ImpSrcImp

end
end CoreLib.Counting
