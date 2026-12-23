module

public import QS.Lib.LargeTiltRowsCheck
import Mathlib.Tactic.Ring

/-! Interpretation of the support calculation. A correction splits into
an allowed linear or quadratic expression over ℂ[ℓy], and a tail in
(c)Nʳ + (ℓ)Nʳ⁺¹. In the quadratic case the allowed expression itself
is in (c)N + (ℓ)N² since the designated last slot vanishes. -/

@[expose] public section

namespace QS.LargeTilt.Rows

open Cert ActiveClock ActiveClock.Packed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Frame A} {w z u : A} {b : Bool}

def terms (p : Frame A) (b : Bool) : Set A :=
  if b then p.offSlots p.basic
  else {x | ∃ a ∈ p.slots, ∃ t ∈ p.offSlots p.slots, x = a*t}

def tail (p : Frame A) (w : A) (b : Bool) : Ideal A :=
  if b then p.off w
  else Ideal.span {p.c} * p.normal w^2 ⊔ Ideal.span {p.l} * p.normal w^3

def Good (p : Frame A) (w : A) (b : Bool) (z : A) : Prop :=
  ∃ q, p.Span (terms p b) q ∧ z-q ∈ tail p w b

theorem Good.zero : Good p w b 0 := ⟨0,.zero,by simp⟩

theorem Good.add (h : Good p w b z) (h' : Good p w b u) : Good p w b (z+u) := by
  obtain ⟨q,hq,e⟩ := h
  obtain ⟨r,hr,f⟩ := h'
  exact ⟨_,hq.add hr,by rw [add_sub_add_comm]; exact add_mem e f⟩

theorem Good.scale (h : Good p w b z) (c : ℂ) : Good p w b (algebraMap ℂ A c*z) := by
  obtain ⟨q,hq,e⟩ := h
  exact ⟨_,hq.scale c,by rw [← mul_sub]; exact Ideal.mul_mem_left _ _ e⟩

section
omit [Algebra ℂ A]

private theorem slot_mem (h : z ∈ p.slots) : z ∈ p.normal w := by
  have hu : p.u ∈ p.normal w := Ideal.subset_span (by simp)
  have hv : p.v ∈ p.normal w := Ideal.subset_span (by simp)
  have hc : p.c ∈ p.normal w := Ideal.subset_span (by simp)
  simp only [Frame.slots,Frame.basic,Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Ideal.mul_mem_left _ _ hu |
    exact Ideal.mul_mem_left _ _ hv | exact Ideal.mul_mem_left _ _ hc | exact Ideal.subset_span (by simp)

private theorem off_cases {S : Set A} (hz : z ∈ p.offSlots S) :
    (∃ t, z = p.c*t) ∨ ∃ t ∈ S, z = p.l*p.y*t := by
  simp only [Frame.offSlots,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hz
  rcases hz with (rfl|rfl|rfl)|⟨t,ht,rfl⟩
  · exact .inl ⟨1,(mul_one _).symm⟩
  · exact .inl ⟨_,mul_comm _ _⟩
  · exact .inl ⟨_,mul_comm _ _⟩
  · exact .inr ⟨_,ht,rfl⟩

theorem c_cut (p : Frame A) : p.c ∈ p.cut := Ideal.subset_span (by simp)
theorem l_cut (p : Frame A) : p.l ∈ p.cut := Ideal.subset_span (by simp)

private theorem off_cut {S : Set A} (hz : z ∈ p.offSlots S) : z ∈ p.cut := by
  rcases off_cases hz with ⟨t,rfl⟩|⟨t,_,rfl⟩
  · exact Ideal.mul_mem_right _ _ (c_cut p)
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (l_cut p))

end

private theorem span_mem {S : Set A} {I : Ideal A} (hs : S ⊆ I) (h : p.Span S z) : z ∈ I := by
  induction h with
  | of hz => exact hs hz
  | zero => exact I.zero_mem
  | mul _ ih | scale _ _ ih => exact I.mul_mem_left _ ih
  | add _ _ h₁ h₂ => exact I.add_mem h₁ h₂

omit [Algebra ℂ A] in
theorem off_le_cut (p : Frame A) (w : A) : p.off w ≤ p.cut :=
  sup_le (Ideal.mul_le_left.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (c_cut p))))
    (Ideal.mul_le_left.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (l_cut p))))

omit [Algebra ℂ A] in
private theorem tail_le : tail p w b ≤ p.off w := by
  cases b
  · apply sup_le_sup
    · exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (by decide : 1 ≤ 2) |>.trans_eq
        (pow_one _))
    · exact Ideal.mul_mono_right (Ideal.pow_le_pow_right (by decide : 2 ≤ 3))
  · exact le_rfl

theorem Good.cut (h : Good p w b z) : z ∈ p.cut := by
  obtain ⟨q,hq,e⟩ := h
  have hs : terms p b ⊆ p.cut := by
    cases b
    · rintro _ ⟨a,_,t,ht,rfl⟩
      exact Ideal.mul_mem_left _ _ (off_cut ht)
    · exact fun _ ht => off_cut (S := p.basic) ht
  simpa only [sub_add_cancel] using add_mem (off_le_cut p w (tail_le e)) (span_mem hs hq)

theorem Good.error (h : Good p w false z) : p.error w z := by
  refine ⟨?_,h⟩
  obtain ⟨q,hq,e⟩ := h
  have hs : terms p false ⊆ p.off w := by
    rintro _ ⟨a,ha,t,ht,rfl⟩
    rcases off_cases ht with ⟨k,rfl⟩|⟨k,hk,rfl⟩
    · rw [mul_left_comm]
      exact Submodule.mem_sup_left (Ideal.mul_mem_mul (Ideal.subset_span (by simp))
        (Ideal.mul_mem_right _ _ (slot_mem ha)))
    · rw [mul_assoc p.l,mul_left_comm]
      exact Submodule.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span (by simp))
        (by rw [pow_two]; exact Ideal.mul_mem_mul (slot_mem ha) (Ideal.mul_mem_left _ _ (slot_mem hk))))
  simpa only [sub_add_cancel] using add_mem (tail_le e) (span_mem hs hq)

variable {x : ℕ → A} {m r : ℕ}

def Fixed (x : ℕ → A) := ∀ i ∈ fixed, x i ∈ (algebraMap ℂ A).range

theorem Fixed.mono_mem (hx : Fixed x) (h : ∀ i, digit m i ≠ 0 → i ∈ fixed) :
    mono x m ∈ (algebraMap ℂ A).range := by
  apply prod_mem
  intro i _
  by_cases hi : digit m i = 0
  · rw [hi,pow_zero]
    exact one_mem _
  exact pow_mem (hx _ (h i hi)) _

omit [Algebra ℂ A] in
private theorem high_mem (h : high m r = true) : mono x m ∈ (point x).normal w ^ r := by
  induction r generalizing m with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ r ih =>
    rw [high] at h
    split at h
    · contradiction
    next i he =>
      have hi := List.mem_of_find?_eq_some he
      have hd : digit m i ≠ 0 := (Nat.blt_eq.mp (List.find?_some (p := fun j => Nat.blt 0 (digit m j)) he)).ne'
      rw [mono_sub_unit x hd,pow_succ]
      apply Ideal.mul_mem_mul (ih h)
      apply Ideal.subset_span
      simp only [normals,List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [point]

private theorem fit_eq (hx : Fixed x) {l : List ℕ} (h : fits m l = true) :
    ∃ c : ℂ, mono x m = algebraMap ℂ A c * (l.map x).prod := by
  induction l generalizing m with
  | nil =>
    obtain ⟨c,hc⟩ := hx.mono_mem (RowLift.suppOk_spec (show RowLift.suppOk fixed 49 m = true from h))
    exact ⟨c,by simpa using hc.symm⟩
  | cons i l ih =>
    rw [fits,Bool.and_eq_true] at h
    obtain ⟨c,hc⟩ := ih h.2
    exact ⟨c,by rw [mono_sub_unit x (Nat.blt_eq.mp h.1).ne',hc,List.map_cons,List.prod_cons]; ring⟩

section
omit [Algebra ℂ A]

private theorem basic_mem {l : List ℕ} (h : l ∈ basic) : (l.map x).prod ∈ (point x).basic := by
  simp only [basic,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [point,Frame.basic]

private theorem slots_mem {l : List ℕ} (h : l ∈ slots) : (l.map x).prod ∈ (point x).slots := by
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [point,Frame.slots]
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (basic_mem h)))

private theorem last_mem {S : List (List ℕ)} {T : Set A}
    (hs : ∀ {l : List ℕ}, l ∈ S → (l.map x).prod ∈ T)
    {l : List ℕ} (h : l ∈ offSlots S) : (l.map x).prod ∈ (point x).offSlots T := by
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl|rfl|rfl <;> simp [point,Frame.offSlots]
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact Or.inr ⟨_,hs ht,by simp [point,mul_assoc]⟩

end

private theorem allowed_good (hx : Fixed x) (h : allowed b m = true) :
    Good (point x) w b (mono x m) := by
  simp only [allowed,List.any_eq_true] at h
  obtain ⟨a,ha,t,ht,k,_,hk⟩ := h
  obtain ⟨c,hc⟩ := fit_eq hx hk
  have ht' : (a.map x).prod * (t.map x).prod ∈ terms (point x) b := by
    cases b
    · exact ⟨_,slots_mem ha,_,last_mem (fun h => slots_mem h) ht,rfl⟩
    · have hnil : a = [] := List.mem_singleton.mp ha
      rw [hnil,List.map_nil,List.prod_nil,one_mul]
      exact last_mem (fun h => basic_mem h) ht
  have hs : ∀ i : ℕ, (point x).Span (terms (point x) b)
      ((a.map x).prod * (t.map x).prod * (((List.replicate i [9,6]).flatten).map x).prod) := by
    intro i
    induction i with
    | zero => simpa using Frame.Span.of ht'
    | succ i ih =>
      rw [List.replicate_succ,List.flatten_cons,List.map_append,List.prod_append]
      simpa only [point,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,one_mul,
        mul_assoc,mul_left_comm,mul_comm] using ih.mul
  simp only [List.map_append,List.prod_append] at hc
  exact ⟨_,(hs k).scale c,by rw [hc,sub_self]; exact zero_mem _⟩

private theorem term_good (hx : Fixed x) (h : term b m = true) :
    Good (point x) w b (mono x m) := by
  simp only [term,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq] at h
  rcases h with (⟨hc,hh⟩|⟨hl,hh⟩)|ha
  · refine ⟨0,.zero,?_⟩
    rw [sub_zero,mono_sub_unit x hc.ne',mul_comm]
    have ht := high_mem (x := x) (w := w) hh
    cases b
    · exact Submodule.mem_sup_left (Ideal.mul_mem_mul (Ideal.subset_span (by simp [point])) ht)
    · exact Submodule.mem_sup_left (Ideal.mul_mem_mul (Ideal.subset_span (by simp [point]))
        (by simpa using ht))
  · refine ⟨0,.zero,?_⟩
    rw [sub_zero,mono_sub_unit x hl.ne',mul_comm]
    have ht := high_mem (x := x) (w := w) hh
    cases b <;> exact Submodule.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span (by simp [point])) ht)
  · exact allowed_good hx ha

theorem good_val (hx : Fixed x) {q : Packed} (h : goodRow b q = true) :
    Good (point x) w b (val x q) := by
  have hh : ∀ t ∈ q.terms, term b t.2 = true := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  unfold val
  generalize q.terms = l at hh ⊢
  induction l with
  | nil => rw [eval_nil]; exact .zero
  | cons t ts ih =>
    rw [eval_cons,← map_intCast (algebraMap ℂ A)]
    exact ((term_good hx (hh t List.mem_cons_self)).scale _).add
      (ih (fun _ ht => hh _ (List.mem_cons_of_mem _ ht)))

end
end QS.LargeTilt.Rows
