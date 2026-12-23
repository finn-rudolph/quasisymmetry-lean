module

public import QS.Proofs.CoreZeroElimTest
import Mathlib.Tactic.Ring

/-! Division by the transverse Laplacian on the dual tests. -/

@[expose] public section

namespace QS.CoreZero.Elim

open Set Filter Topology Background CoreVariation
open scoped ContDiff

noncomputable section

section Powers

/-! Compression to the monomials Zᵐ(−iY)ⁿ. Replacing an arbitrary direction respects both bounds. -/

variable {b : Background} {P : F → Prop} {u r : F} {a : Slot} {k j d h i m n : ℕ}
  {l q : Word}

def powers (b : Background) (m n : ℕ) : Word :=
  List.replicate m (zo b) ++ List.replicate n (yo b)

theorem powers_len (b : Background) (m n : ℕ) : (powers b m n).length = m+n := by
  simp [powers]

theorem powers_z (b : Background) (m n : ℕ) : powers b (m+1) n = zo b :: powers b m n := by
  rw [powers,List.replicate_succ,List.cons_append,powers]

theorem powers_y (b : Background) (m n : ℕ) :
    (powers b m (n+1)).Perm (yo b :: powers b m n) := by
  rw [powers,List.replicate_succ,powers]
  exact List.perm_middle

theorem powers_demand (b : Background) (m n : ℕ) :
    miss (zo b) (powers b m n) = n ∧ miss (yo b) (powers b m n) = m := by
  induction m with
  | zero =>
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      rw [miss_perm _ (powers_y ..),miss_perm _ (powers_y ..)]
      simp only [miss,ite_eq_right (zo_ne b).symm,ite_true,ih.1,ih.2,add_zero,and_self]
  | succ m ih =>
    rw [powers_z]
    simp [miss,zo_ne b,ih]

theorem powers_all {A : Slot → Prop} (p : A (zo b)) (q : A (yo b)) (m n : ℕ) :
    ∀ a ∈ powers b m n, A a := by
  intro a ha
  simp only [powers,List.mem_append,List.mem_replicate] at ha
  rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact p
  exact q

theorem powers_fits (e : 2 ≤ k) (p : m ≤ i) (q : n ≤ h) :
    Fits b k h i (powers b m n) :=
  ⟨powers_all ((Good.z b).up e) ((Good.y b).up e) _ _,
    (powers_demand b m n).1.le.trans q,(powers_demand b m n).2.le.trans p⟩

theorem powers_probe (a : m+n+d = j) (p : m ≤ i) (q : n ≤ h) (e : j ≤ 17) :
    Probe b j d h i 10 (powers b m n) := by
  refine ⟨⟨powers_fits (by decide) p q,le_rfl,?_,?_⟩,?_,?_⟩
  · rw [powers_len]; omega
  · rw [powers_len,a]
  · exact powers_all (A := fun t => t = zo b ∨ t = yo b ∨ t = basis (N b))
      (.inl rfl) (.inr (.inl rfl)) _ _
  rw [powers_len,a]

theorem compress {A : Slot → Prop} {R : Word → Prop}
    (start : 2 ≤ k) (_z : A (zo b)) (_y : A (yo b))
    (move : ∀ {l q : Word}, l.Perm q → R l → R q)
    (pure : ∀ m n, m+n = j → m ≤ i → n ≤ h → R (powers b m n))
    (repair : ∀ a (l : Word), A a → Good b k a → l.length + 1 = j →
      Fits b k (h-1) (i-1) l → a ≠ zo b → a ≠ yo b →
      R (zo b::l) → R (yo b::l) → R (a::l))
    (s : Fits b k h i l) (d : l.length = j) (t : ∀ a ∈ l, A a) : R l := by
  suffices e : ∀ (l : Word) (m n : ℕ), Fits b k h i (l ++ powers b m n) →
      (l ++ powers b m n).length = j → (∀ a ∈ l, A a) → R (l ++ powers b m n) by
    simpa [powers] using e l 0 0 (by simpa [powers]) (by simpa [powers]) t
  intro w
  induction w with
  | nil =>
    intro m n u v _
    simp only [List.nil_append,powers_len] at v
    exact pure m n v ((powers_demand b m n).2.symm.le.trans u.y)
      ((powers_demand b m n).1.symm.le.trans u.z)
  | cons a w ih =>
    intro m n u v g
    rw [List.cons_append] at u v ⊢
    have q : ∀ a ∈ w, A a := fun _ h => g _ (List.mem_cons_of_mem _ h)
    have rZ (p : Fits b k h i (zo b::(w ++ powers b m n))) :
        R (zo b::(w ++ powers b m n)) := by
      have e : (w ++ powers b (m+1) n).Perm (zo b::(w ++ powers b m n)) := by
        rw [powers_z]; exact List.perm_middle
      exact move e (ih _ _ (p.perm e.symm) (e.length_eq.trans v) q)
    have rY (p : Fits b k h i (yo b::(w ++ powers b m n))) :
        R (yo b::(w ++ powers b m n)) := by
      have e := ((powers_y b m n).append_left w).trans List.perm_middle
      exact move e (ih _ _ (p.perm e.symm) (e.length_eq.trans v) q)
    by_cases o : a = zo b
    · subst a; exact rZ u
    by_cases f : a = yo b
    · subst a; exact rY u
    have k₁ := u.z
    have k₂ := u.y
    rw [miss,ite_eq_right o] at k₁
    rw [miss,ite_eq_right f] at k₂
    have p := u.remove o f
    exact repair a _ (g _ (List.mem_cons_self ..)) u.ok.head v p o f
      (rZ ((p.consZ start).relax le_rfl (by omega) (by omega)))
      (rY ((p.consY start).relax le_rfl (by omega) (by omega)))

end Powers

section Transfer

/-! Extend transverse representatives to all slots by the magnetic transport. The derivative of a
direction held fixed inside the test is charged at the next lower order. -/

variable {b : Background} {P : F → Prop} {u r : F} {a : Slot} {k j d h i m n : ℕ}
  {l q : Word}

theorem readout_perm (s : Smooth b u) (p : l.Perm q) :
    Same b (readout l u) (readout q u) := (fr_perm s p).mul _

theorem resN (b : Background) (u : F) (l : Word) :
    readout (basis (N b)::l) u =
      readout (zo b::l) u + readout (zo b::l) u - readout (yo b::l) u := by
  unfold readout
  rw [zo,fr_mult,fr_add]
  funext z x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,fixed]
  ring

theorem powers_rep (c : Closed b P) (p : Paid b P (j-1) 0 h i u)
    (e : ∀ m n, m+n = j → m ≤ i → n ≤ h → P (readout (powers b m n) u-r)) :
    Rep b P j 0 h i u r := by
  refine ⟨p,?_⟩
  intro k l t
  apply compress (A := fun a => a = zo b ∨ a = yo b ∨ a = basis (N b))
    (R := fun l => P (readout l u-r)) (by have := t.start; omega)
    (.inl rfl) (.inr (.inl rfl)) _ e _ t.toFits t.exactSize t.transverse
  · intro v w g s
    exact c.eq s ((readout_perm (p.order.sm (input b)) g).sub (Same.refl _))
  intro a l g _ _ _ n m z y
  have h := (g.resolve_left n).resolve_left m
  subst a
  rw [resN]
  exact c.change (c.sub (c.add z z) y) (by ring)

theorem Rep.promote (c : Closed b P) (p : Rep b P j 0 h i u r)
    (s : P r) (eh : 0 < h) (ei : 0 < i) (d : Paid b P j 1 (h-1) (i-1) (act b.B u)) :
    Paid b P j 0 h i u := by
  refine ⟨p.lower.order,?_⟩
  intro k l t
  by_cases w : l.length ≤ 14
  · exact c.low ((p.lower.order.fr t.ok.live).up (by omega))
  have e := t.top
  by_cases f : l.length ≤ j-1
  · exact p.lower.all ⟨t.toFits,t.start,t.finish,f⟩
  have g : l.length = j := by omega
  have i₀ := t.finish
  have k₀ := t.start
  have v : k ≤ 12 := by omega
  apply compress (A := fun _ => True) (R := fun l => P (fr l u))
    (by omega) trivial trivial _ _ _ t.toFits g (fun _ _ => trivial)
  · intro a w h q
    exact c.eq q (fr_perm (p.lower.order.sm (input b)) h)
  · intro m n u x y
    exact c.unread (c.back (p.eval (powers_probe u x y (by omega))) s)
  intro a w _ q len h' z y j₁ j₂
  apply c.split q v j₁ j₂
  have b₀ : Good b 10 (basis b.B) := .real ((rotB b).up (by decide))
  have r : Test b j 1 (h-1) (i-1) k w := ⟨h',k₀,by omega,len.le⟩
  have p' := p.lower.weaken le_rfl (show h-1+1 ≤ h by omega) (show i-1+1 ≤ i by omega)
  have a' := p'.op_lead c r b₀
  rw [op_basis] at a'
  exact c.forward a' (d.all r)

end Transfer

section Harmonic

/-! Division by Δ is a telescoping sum of adjacent monomial exchanges. There is always a spare Z in the tested slot. -/

variable {b : Background} {P : F → Prop} {u v : F} {j h i k m n : ℕ}

def lapZ (b : Background) (u : F) :=
  op (zo b) (op (zo b) u) - op (zo b) (op (yo b) u)

def Adjacent (b : Background) (P : F → Prop) (j h i : ℕ) (u : F) :=
  ∀ (m n : ℕ), m+2+n = j → m+2 ≤ i → n < h →
    P (readout (powers b (m+2) n) u - readout (powers b (m+1) (n+1)) u)

theorem Adjacent.all (e : Adjacent b P j h i u) (c : Closed b P) (a : h < j)
    (d : m+n = j) (y : m ≤ i) (z : n ≤ h) :
    P (readout (powers b m n) u - readout (powers b (j-h) h) u) := by
  generalize eq : h-n = l
  induction l generalizing m n with
  | zero =>
    rw [show n = h by omega,show m = j-h by omega,sub_self]
    exact c.zero
  | succ l ih =>
    obtain ⟨r,rfl⟩ : ∃ r, m = r+2 := ⟨m-2,by omega⟩
    exact c.chain (e r n d y (by omega))
      (ih (m := r+1) (n := n+1) (by omega) (by omega) (by omega) (by omega))

theorem sig_probe (b : Background) (a : 15 ≤ j) (w : j ≤ 17) (p : j-7 ≤ h) (q : j-8 ≤ i) :
    Probe b j 0 h i 10 (sig b j) := by
  have g : ∀ r : Slot → Prop, r (zo b) → r (yo b) → r (basis (N b)) → ∀ x ∈ sig b j, r x := by
    intro r l u f x hx
    simp only [sig,List.mem_append,List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact l
    · exact u
    exact f
  have len : (sig b j).length = j := by simp [sig]; omega
  refine ⟨⟨⟨g _ ((Good.z b).up (by decide)) ((Good.y b).up (by decide))
    (.real ((rotN b).up (by decide))),?_,?_⟩,le_rfl,by omega,by omega⟩,
    g _ (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl)),by omega⟩
  · have k (r : Word) (n : ℕ) : miss (zo b) (List.replicate n (zo b) ++ r) = miss (zo b) r := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ,miss,ih]
    rw [sig,k]
    apply (miss_le ..).trans
    simp only [List.length_append,List.length_replicate]
    omega
  have k (r : Word) (n : ℕ) :
      miss (yo b) (List.replicate n (zo b) ++ r) = miss (yo b) r + n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,miss,ih,zo_ne b,Nat.add_assoc]
  have g (r : Word) (n : ℕ) : miss (yo b) (List.replicate n (yo b) ++ r) = miss (yo b) r := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,miss,ih]
  rw [sig,k,g]
  have x := miss_le (yo b) (List.replicate (j-15) (basis (N b)))
  rw [List.length_replicate] at x
  omega

theorem Adjacent.rep (e : Adjacent b P j h i u) (c : Closed b P)
    (t : Paid b P (j-1) 0 h i u) (a : h < j)
    (s : Probe b j 0 h i 10 (sig b j)) :
    Rep b P j 0 h i u (pick b j u) := by
  have r := powers_rep c t (fun _ _ d y z => e.all c a d y z)
  apply r.change c
  simpa only [neg_sub,pick,readout] using c.neg (r.eval s)

theorem lapZ_lead {l : Word} (c : Closed b P)
    (t : Paid b P (j-1) 0 (h+2) (i+2) u) (s : Test b j 2 h i k l) :
    P (fr l (lapZ b u) -
       (fr (zo b::zo b::l) u - fr (yo b::zo b::l) u)) := by
  have z := (Good.z b).up (by decide : 2 ≤ 10)
  have y := (Good.y b).up (by decide : 2 ≤ 10)
  have r := s.cons (z.up s.start)
  have m (a : Slot) (g : Good b 10 a) :=
    c.chain ((t.op c g).op_lead c s z) (t.op_lead c r g)
  have q := fr_sub (((t.op c z).op c z).order.sm (input _)) (((t.op c y).op c z).order.sm (input _)) l
  unfold lapZ
  apply c.eq _ (q.symm.sub (Same.refl _))
  rw [sub_sub_sub_comm]
  exact c.sub (m _ z) (m _ y)

theorem adjacent (c : Closed b P) (w : j ≤ 17)
    (t : Paid b P (j-1) 0 (h-1+2) (i-2+2) u)
    (e : ∀ {l}, Probe b j 2 (h-1) (i-2) 10 l → P (readout l (lapZ b u))) :
    Adjacent b P j h i u := by
  intro m n d y z
  have s := powers_probe (b := b) (m := m) (n := n) (d := 2) (j := j)
    (i := i-2) (h := h-1) (by omega) (by omega) (by omega) w
  have k := c.forward (lapZ_lead c t s.toTest) (c.unread (e s))
  rw [powers_z,powers_z]
  have p := powers_y b (m+1) n
  rw [powers_z b m n] at p
  apply c.eq _ ((Same.refl _).sub ((readout_perm (t.order.sm (input _)) p).symm))
  unfold readout
  exact c.scale k (factor_nat b)

end Harmonic

end
end QS.CoreZero.Elim
