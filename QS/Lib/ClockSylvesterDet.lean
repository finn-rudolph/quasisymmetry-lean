module

public import QS.Lib.ClockSylvesterArithmetic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-! Fraction-free determinants at finite-field points. Failure to find a pivot rejects the test. -/

@[expose] public section
namespace QS.ClockProfile.Modular
noncomputable section

/-- `a x + nh y mod M` along two rows of equal length. -/
def combP (M a nh : ℕ) (r : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun x _ k pr => List.rec (motive := fun _ => List ℕ) []
      (fun y pr' _ => forceN (Nat.mod (Nat.add (Nat.mul a x) (Nat.mul nh y)) M) (fun v => v :: k pr')) pr) r

/-- The pivot: the first row whose head is prime to `M`, as (index, head, tail). -/
def findPiv (M : ℕ) (rows : List (List ℕ)) : Option (ℕ × ℕ × List ℕ) :=
  (List.rec (motive := fun _ => ℕ → Option (ℕ × ℕ × List ℕ)) (fun _ => none)
    (fun row _ r i => List.rec (motive := fun _ => Option (ℕ × ℕ × List ℕ)) (r (Nat.succ i))
      (fun h t _ => bif Nat.beq (Nat.gcd h M) 1 then some (i, h, t) else r (Nat.succ i)) row) rows) 0

/-- Every row but the pivot row `k` becomes `a · tail - h · (pivot tail)` mod `M` (`h` its head). -/
def reduceRows (M a k : ℕ) (pt : List ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  (List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => [])
    (fun row _ r i => bif Nat.beq i k then r (Nat.succ i)
      else List.rec (motive := fun _ => List ℕ) [] (fun h t _ => combP M a (Nat.sub M h) t pt) row :: r (Nat.succ i))
    rows) 0

/-- Fraction-free elimination mod `M` of a matrix of order `s`, with `det(A₀) F ≡ C det(A)` as invariant: a step
with pivot head `a` at index `k` and `s` other rows gives `F ← F a^s (-1)^k`, `C ← C a`. Returns the final `(F, C)`
(`det(A₀) F ≡ C`), or `none` if some step finds no pivot or the shape is wrong. -/
def detLoop (M : ℕ) : ℕ → ℕ → ℕ → List (List ℕ) → Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List (List ℕ) → Option (ℕ × ℕ))
    (fun F C rows => bif isNilL rows then some (F, C) else none)
    (fun s r F C rows => Option.rec (motive := fun _ => Option (ℕ × ℕ)) none
      (fun piv => forceN (Nat.mod (Nat.mul (Nat.mul F (Nat.mod (Nat.pow piv.2.1 s) M)) (negPow M piv.1)) M)
        (fun F' => forceN (Nat.mod (Nat.mul C piv.2.1) M)
          (fun C' => r F' C' (reduceRows M piv.2.1 piv.1 piv.2.2 rows))))
      (findPiv M rows))

private noncomputable def seek (M : ℕ) (rows : List (List ℕ)) : ℕ → Option (ℕ × ℕ × List ℕ) :=
  List.rec (fun _ => none) (fun row _ r i => List.rec (r (i+1))
    (fun h t _ => bif Nat.beq (Nat.gcd h M) 1 then some (i,h,t) else r (i+1)) row) rows

private theorem seek_spec {M : ℕ} (rs : List (List ℕ)) (start k a : ℕ) (t : List ℕ)
    (h : seek M rs start = some (k,a,t)) :
    ∃ j, k = start+j ∧ rs[j]? = some (a::t) := by
  induction rs generalizing start with
  | nil => contradiction
  | cons row rs ih =>
    have next (hh : seek M rs (start+1) = some (k,a,t)) : ∃ j, k = start+j ∧ (row::rs)[j]? = some (a::t) := by
      obtain ⟨j,hk,hj⟩ := ih _ hh
      exact ⟨j+1, by omega, hj⟩
    cases row with
    | nil => exact next h
    | cons b bs =>
      change (bif Nat.beq (b.gcd M) 1 then some (start,b,bs) else seek M rs (start+1)) = _ at h
      cases he : Nat.beq (b.gcd M) 1 with
      | false => exact next (by simpa [he] using h)
      | true =>
        simp only [he, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨0,rfl,rfl⟩

theorem findPiv_spec {M k a : ℕ} {t : List ℕ} {rs : List (List ℕ)} (h : findPiv M rs = some (k,a,t)) :
    rs[k]? = some (a::t) := by
  obtain ⟨j,hk,hj⟩ := seek_spec rs 0 k a t h
  simpa [hk] using hj

def reduceRow (M a : ℕ) (pt : List ℕ) : List ℕ → List ℕ
  | [] => []
  | h :: t => combP M a (M-h) t pt

private noncomputable def skipping {α β : Type} (f : α → β) (k : ℕ) (rs : List α) : ℕ → List β :=
  List.rec (fun _ => []) (fun row _ r i => bif Nat.beq i k then r (i+1) else f row :: r (i+1)) rs

private theorem skipping_past {α β : Type} (f : α → β) (k i : ℕ) (rs : List α) (h : k < i) :
    skipping f k rs i = rs.map f := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    change (bif Nat.beq i k then skipping f k rs (i+1) else f r :: skipping f k rs (i+1)) = _
    simp [raw_beq_false (by omega : i ≠ k), ih (i+1) (by omega)]

private theorem skipping_eq {α β : Type} (f : α → β) (j i : ℕ) (rs : List α) :
    skipping f (i+j) rs i = (rs.eraseIdx j).map f := by
  induction rs generalizing j i with
  | nil => simp [skipping]
  | cons row rs ih =>
    change (bif Nat.beq i (i+j) then skipping f (i+j) rs (i+1) else f row :: skipping f (i+j) rs (i+1)) = _
    cases j with
    | zero => simp [skipping_past]
    | succ j =>
      simp only [raw_beq_false (by omega : i ≠ i+(j+1)), Bool.cond_false, List.eraseIdx_cons_succ, List.map_cons]
      rw [show i+(j+1) = i+1+j by omega, ih]

theorem reduceRows_eq (M a k : ℕ) (pt : List ℕ) (rows : List (List ℕ)) :
    reduceRows M a k pt rows = (rows.eraseIdx k).map (reduceRow M a pt) := by
  change skipping (fun (row : List ℕ) => List.rec (motive := fun _ => List ℕ) [] (fun h t _ => combP M a (M-h) t pt) row) k rows 0 = _
  have he : (fun (row : List ℕ) => List.rec (motive := fun _ => List ℕ) [] (fun h t _ => combP M a (M-h) t pt) row) = reduceRow M a pt := by
    funext row; cases row <;> rfl
  rw [he]
  simpa using skipping_eq (reduceRow M a pt) k 0 rows

theorem combP_eq (M a b : ℕ) (x y : List ℕ) : combP M a b x y =
    List.zipWith (fun v w => (a*v+b*w)%M) x y := by
  induction x generalizing y with
  | nil => rfl
  | cons v x ih =>
    cases y with
    | nil => rfl
    | cons w y =>
      change forceN _ (fun z => z :: combP M a b x y) = _
      rw [forceN_eq, ih]; rfl

theorem reduceRow_spec (M a : ℕ) (hm : 0 < M) (pt row : List ℕ) {n : ℕ}
    (hp : pt.length = n) (hr : row.length = n+1) (hb : ∀ v ∈ row, v < M) :
    (reduceRow M a pt row).length = n ∧ (∀ v ∈ reduceRow M a pt row, v < M) ∧
    ∀ j < n, ((reduceRow M a pt row).getD j 0 : ZMod M) =
      a * (row.getD (j+1) 0 : ZMod M) - (row.getD 0 0 : ZMod M) * (pt.getD j 0 : ZMod M) := by
  cases row with
  | nil => simp at hr
  | cons h t =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr
    rw [reduceRow, combP_eq]
    refine ⟨by simp [hr,hp], ?_, ?_⟩
    · intro v hv; obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
      rw [List.getElem_zipWith]; exact Nat.mod_lt _ hm
    · intro j hj
      have ht : j < t.length := by omega
      have hp' : j < pt.length := by omega
      have hh := (hb h (by simp)).le
      simp [List.getD, List.getElem_zipWith, ht, hp', Nat.cast_sub hh, sub_eq_add_neg]

/-- Move the pivot conceptually by expanding in its column. Rows on either side keep their order. -/
theorem fractionFree_step {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (k : Fin (n+1)) (B : Matrix (Fin n) (Fin n) R)
    (hB : ∀ i j, B i j = A k 0 * A (k.succAbove i) j.succ - A (k.succAbove i) 0 * A k j.succ) :
    (A k 0)^n * (-1)^k.val * A.det = A k 0 * B.det := by
  let scale (i : Fin (n+1)) : R := if i = k then 1 else A k 0
  let coeff (i : Fin (n+1)) : R := if i = k then 0 else -A i 0
  let D : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => scale i * A i j
  let T : Matrix (Fin (n+1)) (Fin (n+1)) R := Matrix.of fun i j => D i j + coeff i * D k j
  have hd : T.det = D.det := Matrix.det_eq_of_forall_row_eq_smul_add_const coeff k (by simp [coeff]) (by intros; rfl)
  have hp : ∏ i, scale i = A k 0 ^ n := by
    rw [Fin.prod_univ_succAbove scale k]; simp [scale, Fin.succAbove_ne]
  have hd' : D.det = A k 0 ^ n * A.det := by
    rw [← hp]; exact Matrix.det_mul_column scale A
  have hb : T.submatrix k.succAbove Fin.succ = B := by
    ext i j; simp [T, D, scale, coeff, Fin.succAbove_ne, hB, sub_eq_add_neg]
  have ht : T.det = (-1)^k.val * A k 0 * B.det := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single k, hb]
    · simp [T,D,scale,coeff]
    · intro i _ hi
      have hz : T i 0 = 0 := by simp [T,D,scale,coeff,hi]; ring
      rw [hz, mul_zero, zero_mul]
    · simp
  have he := hd'.symm.trans (hd.symm.trans ht)
  have hsign : (-1:R)^k.val * (-1)^k.val = 1 := by rw [← mul_pow]; simp
  calc
    _ = (-1)^k.val * (A k 0 ^ n * A.det) := by ring
    _ = _ := by rw [he, ← mul_assoc, ← mul_assoc, hsign, one_mul]

def denseMat (M n : ℕ) (rs : List (List ℕ)) : Matrix (Fin n) (Fin n) (ZMod M) :=
  Matrix.of fun i j => ((rs.getD i []).getD j 0 : ℕ)

private theorem eraseIdx_getD {α : Type} (d : α) (rs : List α) {n : ℕ} (hlen : rs.length = n+1)
    (k : Fin (n+1)) (i : Fin n) : (rs.eraseIdx k).getD i d = rs.getD (k.succAbove i) d := by
  simp only [List.getD, List.getElem?_eraseIdx, Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def]; omega

theorem dense_step {M n k a : ℕ} (hm : 0 < M) (pt : List ℕ) (rs : List (List ℕ))
    (hsize : rs.length = n+1) (hrows : ∀ r ∈ rs, r.length = n+1 ∧ ∀ v ∈ r, v < M)
    (hp : findPiv M rs = some (k,a,pt)) :
    let rs' := reduceRows M a k pt rs
    rs'.length = n ∧ (∀ r ∈ rs', r.length = n ∧ ∀ v ∈ r, v < M) ∧
    (a : ZMod M)^n * (-1)^k * (denseMat M (n+1) rs).det = a * (denseMat M n rs').det := by
  dsimp only
  have hp' := findPiv_spec hp
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp hp'
  let pivot : Fin (n+1) := ⟨k, by omega⟩
  have hrp : a::pt ∈ rs := he ▸ List.getElem_mem hk
  have hlp : pt.length = n := by simpa using (hrows _ hrp).1
  rw [reduceRows_eq]
  have her : (rs.eraseIdx k).length = n := by rw [List.length_eraseIdx_of_lt hk, hsize]; simp
  refine ⟨by simp [her], ?_, ?_⟩
  · intro r hr; obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hl,hb⟩ := hrows row (List.mem_of_mem_eraseIdx hrow)
    exact (reduceRow_spec _ _ hm _ _ hlp hl hb).imp_right And.left
  · let A := denseMat M (n+1) rs
    have ha : A pivot 0 = (a : ZMod M) := by simp [A,denseMat,pivot,List.getD,hp']
    rw [← ha]
    apply fractionFree_step A pivot
    intro i j
    let row := rs.getD (pivot.succAbove i) []
    have hi : (pivot.succAbove i).val < rs.length := by rw [hsize]; exact (pivot.succAbove i).isLt
    have hrow : row ∈ rs := by simp [row,hi]
    have hri : i.val < (rs.eraseIdx k).length := by rw [her]; exact i.isLt
    have hh := (reduceRow_spec M a hm pt row hlp (hrows _ hrow).1 (hrows _ hrow).2).2.2 j j.isLt
    have he' := eraseIdx_getD [] rs hsize pivot i
    have hread : ((rs.eraseIdx k).map (reduceRow M a pt)).getD i [] = reduceRow M a pt row := by
      change _ = reduceRow M a pt (rs.getD (pivot.succAbove i) [])
      rw [← he']; simp [List.getD, hri, pivot]
    change (((((rs.eraseIdx k).map (reduceRow M a pt)).getD i []).getD j 0 : ℕ) : ZMod M) = _
    rw [hread, hh, ha]
    have hpt : A pivot j.succ = (pt.getD j 0 : ZMod M) := by simp [A,denseMat,pivot,List.getD,hp']
    rw [hpt]; rfl

theorem detLoop_sound {M : ℕ} (hm : 0 < M) (n F C : ℕ) (rows : List (List ℕ))
    (hs : rows.length = n) (hb : ∀ row ∈ rows, row.length = n ∧ ∀ v ∈ row, v < M)
    (R : ZMod M) (hinv : R * F = C * (denseMat M n rows).det) {Fo V : ℕ}
    (hr : detLoop M n F C rows = some (Fo,V)) : R * Fo = V := by
  induction n generalizing rows F C with
  | zero =>
    have he : rows = [] := by simpa using hs
    subst rows
    change some (F,C) = some (Fo,V) at hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    simpa using hinv
  | succ n ih =>
    change Option.rec (motive := fun _ : Option (ℕ × ℕ × List ℕ) => Option (ℕ × ℕ)) none (fun piv => forceN (F*(piv.2.1^n%M)*negPow M piv.1%M) (fun F' =>
      forceN (C*piv.2.1%M) (fun C' => detLoop M n F' C' (reduceRows M piv.2.1 piv.1 piv.2.2 rows))))
      (findPiv M rows) = _ at hr
    cases hp : findPiv M rows with
    | none => simp [hp] at hr
    | some piv =>
      obtain ⟨k,a,pt⟩ := piv
      have ⟨hs',hb',he⟩ := dense_step hm pt rows hs hb hp
      simp only [hp, forceN_eq] at hr
      apply ih _ _ _ hs' hb' _ hr
      simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, cast_negPow hm]
      linear_combination (a : ZMod M)^n * (-1 : ZMod M)^k * hinv + (C : ZMod M) * he

end
end QS.ClockProfile.Modular
