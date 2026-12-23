module

public import QS.Proofs.AlgLargeTiltTop
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The slow parameter ℓy and the off-section linear corrections.
The angular forcing is a sum of rates −2, 2 and 6. None resonates
with the angular rates 4 and 7. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w x y : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w} {k : ℤ}

def Frame.slow (p : Frame A) := p.l*p.y

theorem Frame.slow_mem (p : Frame A) (w : A) (hx : x ∈ p.normal w) :
    p.slow*x ∈ p.side w := by
  rw [slow,mul_assoc]
  exact p.lside w (Ideal.mul_mem_left _ _ hx)

theorem Frame.slow_mem2 (p : Frame A) (w : A) (hx : x ∈ p.normal w^2) :
    p.slow*x ∈ p.off w := by
  rw [slow,mul_assoc]
  exact Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span rfl) (Ideal.mul_mem_left _ _ hx))

theorem Frame.high3 (p : Frame A) (w : A) (hx : x ∈ p.normal w) (hy : y ∈ p.normal w^2) :
    y*x ∈ p.rest w 1 := by
  apply Ideal.mem_sup_right
  rw [pow_succ]
  exact Ideal.mul_mem_mul hy hx

theorem Flat.slow (f : Flat p E h w) : E p.slow = 4*p.a*p.slow := by
  rw [Frame.slow,E.leibniz,smul_eq_mul,smul_eq_mul,f.dy,f.dl]; ring

theorem Flat.multiply (f : Flat p E h w) (c : ℂ) (hx : x ∈ p.normal w)
    (hy : E x-c • x-y ∈ p.normal w^2) :
    E (p.slow*x)-c • (p.slow*x)-p.slow*y ∈ p.off w := by
  have h1 := p.slow_mem2 w hy
  have h2 := p.slow_mem2 w (mul2 (p.na w) hx)
  convert add_mem h1 (Ideal.mul_mem_left _ 4 h2) using 1
  rw [E.leibniz,smul_eq_mul,smul_eq_mul,f.slow,Algebra.smul_def,Algebra.smul_def]
  ring

namespace Point

variable (q : Point f χ)

theorem slow_mode {a b : ℂ} (e : q.toProbe.Mode x k a b) :
    q.toProbe.Mode (p.slow*x) k 0 0 := by
  have hx := e.first.mem
  rw [pow_one] at hx
  have hy := e.next.mem
  have h : E (p.slow*x)-(k:ℂ) • (p.slow*x) ∈ p.off w := by
    simpa only [mul_zero,sub_zero] using f.multiply k hx (y := 0) (by rwa [sub_zero])
  refine ⟨e.bound,Or.inr rfl,.silent (q.quiet (n := 0) ?_),by rw [mul_zero]; exact q.off2 h⟩
  rw [p.rest_zero]; exact Ideal.mem_sup_left (p.slow_mem w hx)

theorem slow_lift {a b : ℂ} (e : q.toProbe.Lift x a b) :
    q.toProbe.Lift (p.slow*x) 0 0 := by
  induction e with
  | ofMode m => exact .ofMode (q.slow_mode m)
  | add _ _ u v => simpa only [mul_add,add_zero] using u.add v
  | scale c _ u => rw [mul_smul_comm]; simpa only [mul_zero] using u.scale c

theorem silent_mode (k : ℤ) (hk : k ≤ 7) (hx : x ∈ p.side w)
    (h : E x-(k:ℂ) • x ∈ p.rest w 1) : q.toProbe.Mode x k 0 0 := by
  refine ⟨hk,Or.inr rfl,.silent (q.quiet (n := 0) ?_),by rw [mul_zero]; exact q.quiet2 h⟩
  rw [p.rest_zero]; exact Ideal.mem_sup_left hx

theorem mc : q.toProbe.Mode p.c 2 0 0 := by
  refine q.silent_mode 2 (by decide) (p.cside w) ?_
  convert Ideal.mul_mem_left _ 2 (p.high3 w (p.nc w) (p.off_le w f.rate)) using 1
  simp only [f.dc,Algebra.smul_def,Int.cast_ofNat,map_ofNat]; ring

theorem myc : q.toProbe.Mode (p.y*p.c) 6 0 0 := by
  refine q.silent_mode 6 (by decide) (Ideal.mul_mem_left _ _ (p.cside w)) ?_
  have h : 4*(p.a-p.u)+2*(f.ρ-1) ∈ p.normal w :=
    add_mem (Ideal.mul_mem_left _ _ (sub_mem (p.na w) (p.nu w)))
      (Ideal.mul_mem_left _ _ (Flat.offN f.rate))
  have u := Ideal.mul_mem_mul (Ideal.mul_mem_left _ p.y (p.cside w)) h
  rw [← p.off_eq] at u
  convert p.off_rest w u using 1
  rw [E.leibniz,smul_eq_mul,smul_eq_mul,f.dy,f.dc]
  simp only [Algebra.smul_def,Int.cast_ofNat,map_ofNat]; ring

theorem mlc : q.toProbe.Mode (p.l*p.c) (-2) 0 0 := by
  refine q.silent_mode (-2) (by decide) (Ideal.mul_mem_left _ _ (p.cside w)) ?_
  have h : 4*p.u+2*(f.ρ-1) ∈ p.normal w :=
    add_mem (Ideal.mul_mem_left _ _ (p.nu w)) (Ideal.mul_mem_left _ _ (Flat.offN f.rate))
  have u := Ideal.mul_mem_mul (Ideal.mul_mem_left _ p.l (p.cside w)) h
  rw [← p.off_eq] at u
  convert p.off_rest w u using 1
  rw [E.leibniz,smul_eq_mul,smul_eq_mul,f.dl,f.dc]
  simp only [Algebra.smul_def,Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat]; ring

theorem mslow {x : A} {k : ℤ} (hk : k ≤ 7) (hx : x ∈ p.normal w)
    (e : E x-(k:ℂ) • x ∈ p.normal w^2) : q.toProbe.Mode (p.slow*x) k 0 0 := by
  apply q.silent_mode k hk (p.slow_mem w hx)
  apply p.off_rest
  simpa only [mul_zero,sub_zero] using f.multiply k hx (y := 0) (by rwa [sub_zero])

def Extra (q : Point f χ) (x : A) :=
  ∃ k : ℤ, (k = -2 ∨ k = 2 ∨ k = 6) ∧ q.toProbe.Mode x k 0 0

theorem extra (hx : x ∈ p.offSlots p.basic) : q.Extra x := by
  rcases hx with hx|⟨a,ha,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨2,by decide,q.mc⟩
    · exact ⟨6,by decide,q.myc⟩
    exact ⟨-2,by decide,q.mlc⟩
  change q.Extra (p.slow*a)
  simp only [Frame.basic,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,q.mslow (by decide) (p.nu w) (by
      simpa only [Algebra.smul_def,Int.cast_ofNat,map_ofNat] using f.linear_u)⟩
  · exact ⟨2,by decide,q.mslow (by decide) (p.nv w) (by
      simpa only [Algebra.smul_def,Int.cast_ofNat,map_ofNat] using f.linear_v)⟩
  · exact ⟨2,by decide,q.slow_mode q.mc⟩
  · exact ⟨6,by decide,q.mslow (by decide) (p.nU w) (by
      simpa only [Algebra.smul_def,Int.cast_ofNat,map_ofNat] using f.linear_U)⟩
  · exact ⟨6,by decide,q.mslow (by decide) (p.nV w) (by
      simpa only [Algebra.smul_def,Int.cast_ofNat,map_ofNat] using f.linear_V)⟩
  · exact ⟨6,by decide,q.slow_mode q.myc⟩
  exact ⟨-2,by decide,q.slow_mode q.mlc⟩

end Point
end
end QS.LargeTilt
