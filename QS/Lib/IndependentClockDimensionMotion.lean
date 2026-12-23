module

public import QS.Lib.IndependentClockDimensionSlice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A moving direction at a pole. Algebraicity of the residue of a
bounded element is expressed by one polynomial becoming small. This
criterion pulls back without any choice of a common residue field. -/

@[expose] public section

namespace QS.IndependentClock.Slice

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField Polynomial

noncomputable section

variable {K L : Type*} [Field K] [Field L]

private theorem represent {B : Type*} [Field B] [Algebra B L] (t : L) {l : List L}
    (ha : ∀ a ∈ l, IsAlgebraic B a) :
    ∃ q : (algebraicClosure B L)[X], aeval t q = horner t l := by
  induction l with
  | nil => exact ⟨0,map_zero _⟩
  | cons a l ih =>
    obtain ⟨q,hq⟩ := ih (fun x hx => ha _ (List.mem_cons_of_mem _ hx))
    let u : algebraicClosure B L := ⟨a,mem_algebraicClosure_iff.mpr (ha _ List.mem_cons_self)⟩
    exact ⟨C u+X*q,by rw [map_add,aeval_C,map_mul,aeval_X,hq]; rfl⟩

theorem coefficients {B : Type*} [Field B] [Algebra B L] {t : L} {l : List L}
    (ht : Transcendental B t) (ha : ∀ a ∈ l, IsAlgebraic B a) (hz : horner t l = 0) :
    ∀ a ∈ l, a = 0 := by
  have hn : t ≠ 0 := ht.ne_zero
  have ht' : Transcendental (algebraicClosure B L) t :=
    fun h => ht (isIntegral_trans t h.isIntegral).isAlgebraic
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := fun x (hx : x ∈ l) => ha x (List.mem_cons_of_mem _ hx)
    obtain ⟨q,hq⟩ := represent t h₁
    let u : algebraicClosure B L := ⟨a,mem_algebraicClosure_iff.mpr (ha _ List.mem_cons_self)⟩
    have he : C u+X*q = 0 := by
      by_contra he
      apply ht'
      exact ⟨_,he,by rw [map_add,aeval_C,map_mul,aeval_X,hq]; exact hz⟩
    have h₀ : u = 0 := by simpa using congrArg (Polynomial.eval 0) he
    have ha₀ : a = 0 := congrArg Subtype.val h₀
    rw [horner,ha₀,zero_add] at hz
    exact List.forall_mem_cons.mpr ⟨ha₀,ih h₁ ((mul_eq_zero.mp hz).resolve_left hn)⟩

theorem horner_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (t : R) (l : List R) : φ (horner t l) = horner (φ t) (l.map φ) := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => rw [horner,map_add,map_mul,ih,List.map_cons,horner]

variable [Algebra ℝ K] {B E : IntermediateField ℝ K} {o : K → ℚ}
  {a z g : K} {l : List K}

def Over (B : IntermediateField ℝ K) (o : K → ℚ) (a : K) : Prop :=
  ∃ q : B[X], q ≠ 0 ∧ Higher o (aeval a q) 0

structure Moving (B : IntermediateField ℝ K) (o : K → ℚ) (g : K) (l : List K) : Prop where
  order : IsOrder o
  unit : ∀ y ∈ B, y ≠ 0 → o y = 0
  pole : o g = -1
  varies : ∀ r ∈ l, r ≠ 0 → o r < 0 → (∀ x ∈ l, OrdGe o x (o r)) →
    ¬∀ x ∈ l, Over B o (x/r)

theorem over_iff (ho : IsOrder o) (c : Disk.Center (flat ho) B)
    (π : (flat ho).ring →+* L) [Algebra B L] (hπ : algebraMap B L = π.comp c.lift)
    (hk : ∀ u, π u = 0 ↔ Higher o u.val 0) (u : (flat ho).ring) :
    Over B o u.val ↔ IsAlgebraic B (π u) := by
  let := c.lift.toAlgebra
  have he (q : B[X]) : aeval (π u) q = π (aeval u q) := by
    have hh : (algebraMap B L).comp (RingHom.id B) = π.comp (algebraMap B (flat ho).ring) := hπ
    simpa only [Polynomial.map_id] using! (map_aeval_eq_aeval_map hh q u).symm
  have he' (q : B[X]) : (aeval u q).val = aeval u.val q := by
    have hh : (algebraMap B K).comp (RingHom.id B) =
        (flat ho).ring.subtype.comp (algebraMap B (flat ho).ring) := rfl
    simpa only [Polynomial.map_id] using! map_aeval_eq_aeval_map hh q u
  constructor
  · rintro ⟨q,hq,hu⟩
    exact ⟨q,hq,by rw [he,hk,he']; exact hu⟩
  · rintro ⟨q,hq,hu⟩
    rw [he,hk,he'] at hu
    exact ⟨q,hq,hu⟩

omit [Algebra ℝ K] in
theorem div_horner (z r : K) (l : List K) :
    horner z (l.map (· / r)) = horner z l/r := by
  induction l with
  | nil => simp [horner]
  | cons a l ih => rw [List.map_cons,horner,ih,horner,add_div,mul_div_assoc]

theorem motion (ho : IsOrder o) (hu : ∀ y ∈ B, y ≠ 0 → o y = 0)
    (ht : Transcendental B z) (hu' : ∀ y ∈ Extension B z, y ≠ 0 → o y = 0)
    (hf : OrdGe o (horner z l) 0) (hg : o g = -1) :
    Moving B o g l := by
  let p := flat ho
  have c : Disk.Center p B := ⟨le_top,hu⟩
  have d : Disk.Center p (Extension B z) := ⟨le_top,hu'⟩
  obtain ⟨L,_,π,_,_,hk,_⟩ := p.residue
  let := (π.comp c.lift).toAlgebra
  let φ := π.comp d.lift
  let i := RingHom.id B
  let := (inclusion (base_le (k := B) (z := z))).toRingHom.toAlgebra
  let w : Extension B z := ⟨z,variable_mem⟩
  have ht' : Transcendental B w :=
    Transcendental.of_ringHom_of_comp_eq i (Extension B z).val ht Function.injective_id rfl
  have ht'' : Transcendental B (φ w) :=
    ht'.ringHom_of_comp_eq i φ Function.surjective_id φ.injective rfl
  refine ⟨ho,hu,hg,?_⟩
  intro r hr hn hr' hb ha
  classical
  let f (x : K) : p.ring := if h : x ∈ l then
    ⟨x/r,by trivial,by simpa using ho.ge_div (hb x h) hn⟩ else 0
  have hv (x : K) (hx : x ∈ l) : (f x).val = x/r := by simp [f,hx]
  have he : horner (φ w) ((l.map f).map π) = 0 := by
    change horner (π (d.lift w)) _ = 0
    rw [← horner_map,hk]
    change Higher o (p.ring.subtype _) 0
    rw [horner_map,List.map_map,
      show l.map (p.ring.subtype ∘ f) = l.map (· / r) from List.map_congr_left hv,div_horner]
    exact Higher.of_ge (ho.ge_div hf hn) (by linarith)
  have hm : ∀ u ∈ (l.map f).map π, IsAlgebraic B u := by
    intro u hu
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hu
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv'
    rw [← over_iff ho c π rfl hk,hv _ hx]
    exact ha x hx
  have hz := coefficients ht'' hm he (π (f r)) (List.mem_map_of_mem (List.mem_map_of_mem hr))
  have hh := (hk _).mp hz
  rw [hv _ hr,div_self hn] at hh
  exact lt_irrefl _ (ho.one ▸ hh.resolve_left one_ne_zero : (0 : ℚ) < 0)

end
end QS.IndependentClock.Slice
