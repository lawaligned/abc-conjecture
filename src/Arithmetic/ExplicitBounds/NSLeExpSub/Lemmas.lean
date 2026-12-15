import Arithmetic.ExplicitBounds.NSLeExpSub.LetI

section

noncomputable section

open NS287.V IntermediateField
open scoped WithZero

namespace ExplicitBounds2.NSLeExpSub

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

omit [IsAlgClosed k] [Struct69 k F] in
private theorem gen_eq_top (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem aux240 {x : F} (hx : TranscendentalAndIsSeparable k x) :
    have := struct9 (k := k) hx
    ∃ e : Option k ≃ fn3 k k⟮x⟯, ∀ (c : k) (b : fn3 k k⟮x⟯),
      b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := struct9 (k := k) hx
  obtain ⟨e, -, he⟩ := none_eq_sub_one (gen_eq_top (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← varWt_eq, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem aux267 {x : F} (hx : TranscendentalAndIsSeparable k x) :
    have := struct9 (k := k) hx
    ∃ e : Option k ≃ fn3 k k⟮x⟯, ∀ (c : k) (b : fn3 k k⟮x⟯),
      (b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := struct9 (k := k) hx
  obtain ⟨e, he⟩ := aux240 hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : TranscendentalAndIsSeparable k x)
include hx

theorem aux302 :
    have := struct9 (k := k) hx
    ∃! b : fn3 k k⟮x⟯, b.fn66 (AdjoinSimple.gen k x) < 0 ∧ b.fn66 (AdjoinSimple.gen k x) = -1 := by
  have := struct9 (k := k) hx
  obtain ⟨e, he⟩ := aux267 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem aux368 (Q : fn3 k F) :
    have := struct9 (k := k) hx
    haveI : Nonempty (fn3 k k⟮x⟯) := inferInstance
    ∀ b : fn3 k k⟮x⟯, b.fn66 (AdjoinSimple.gen k x) < 0 →
      ((variableTranscendentalAndInclude x).eq52 Q = b ↔ Q.fn66 x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := aux267 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (variableTranscendentalAndInclude x).eq_mul7 Q (AdjoinSimple.gen k x)
  have hp := (variableTranscendentalAndInclude x).zero_lt9 Q
  change Q.fn66 x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem aux263 (c : k) :
    have := struct9 (k := k) hx
    ∃! b : fn3 k k⟮x⟯, 0 < b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := struct9 (k := k) hx
  obtain ⟨e, he⟩ := aux267 hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem aux309 (c : k) (Q : fn3 k F) :
    have := struct9 (k := k) hx
    haveI : Nonempty (fn3 k k⟮x⟯) := inferInstance
    ∀ b : fn3 k k⟮x⟯, 0 < b.fn66 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((variableTranscendentalAndInclude x).eq52 Q = b ↔ 0 < Q.fn66 (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := aux267 hx
  have h := he c
  have hm := (variableTranscendentalAndInclude x).eq_mul7 Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (variableTranscendentalAndInclude x).zero_lt9 Q
  have hφ : (variableTranscendentalAndInclude x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end ExplicitBounds2.NSLeExpSub
