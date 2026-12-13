import P50

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

/-! Integral tangent coordinates. P is already sheared by the integer
through which the two minimizers would have to pass. -/

def count (R : L4 →+ ℤ) (w x : L4) := R x - R w

def det (H P : L4 →+ ℤ) (w x y : L4) :=
  count H w y * count P w x - count H w x * count P w y

structure Pit (A : Set L4) (H P Q : L4 →+ ℤ) (w : L4) : Prop where
  base : w∈A
  down : ∃x∈A,H x<H w
  flat : ∀x∈A,H x=H w → P w≤P x ∧ Q x≤Q w ∧ (P x=P w → Q x=Q w → x=w)
  cross : ∀x∈A,H x<H w → ∀y∈A,H w<H y →
    0<det H P w x y ∧ det H Q w x y<0 ∧ count H w y < det H P w x y-det H Q w x y

def Tilt (H P Q : L4 →+ ℤ) (F : Tone) :=
  ∃ K L J:ℝ,0<K ∧ 0<L ∧ ∀ x, F x = -K*P x+L*Q x+J*H x

def Turn (A : Set L4) (H P Q : L4 →+ ℤ) (w : L4) (F : Tone) :=
  Tilt H P Q F ∧ Summit A F w ∧
  (∃x∈A,H w<H x ∧ F x=F w ∧ P x≤P w) ∧
  (∃x∈A,H w<H x ∧ F x=F w ∧ P w≤P x) ∧
  (∃x∈A,H w<H x ∧ F x=F w ∧ P x≠P w)

theorem Pit.lower (M : Pit A H P Q w) (hx : x∈A) (hx' : H x<H w)
    (hy : y∈A) (hy' : H w<H y) (eq : F y=F w)
    (K L J : ℝ) (hk : 0<K ∨ 0<L) (hp : 0≤K) (hq : 0≤L)
    (f : ∀ x, F x = -K*P x+L*Q x+J*H x) : F x<F w := by
  obtain ⟨hp',hq',_⟩ := M.cross _ hx hx' _ hy hy'
  have he : K*(det H P w x y:ℝ) + L* -(det H Q w x y:ℝ)>0 := by
    have p : 0<(det H P w x y:ℝ) := Int.cast_pos.mpr hp'
    have q : 0< -(det H Q w x y:ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hq')
    rcases hk with h|h
    · exact add_pos_of_pos_of_nonneg (mul_pos h p) (mul_nonneg hq q.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hp p.le) (mul_pos h q)
  have hz : (0:ℝ)<count H w y := Int.cast_pos.mpr (sub_pos.mpr hy')
  have hh : ((F w-F x)*count H w y:ℝ) > 0 := by
    have rel : (F w-F x)*(count H w y:ℝ)+(F y-F w)*(count H w x:ℝ) =
        K*(det H P w x y:ℝ) + L* -(det H Q w x y:ℝ) := by
      simp only [f,det,count];push_cast;ring
    rw [eq,sub_self,zero_mul,add_zero] at rel
    rw [rel];exact he
  exact sub_pos.mp (pos_of_mul_pos_left hh hz.le)

theorem Turn.high (M : Pit A H P Q w) (D : Turn A H P Q w F)
    (hx : x∈A) (eq : F x=F w) (hne : x≠w) : H w<H x := by
  obtain ⟨⟨K,L,J,hk,hl,f⟩,_,⟨y,hy,hy',e,_⟩,_⟩ := D
  by_contra! h
  rcases h.lt_or_eq with h|h
  · exact eq.not_lt (M.lower hx h hy hy' e K L J (.inl hk) hk.le hl.le f)
  obtain ⟨hp,hq,uniq⟩ := M.flat _ hx h
  rw [f,f,h] at eq
  have hp' := mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℝ) |>.mpr hp) hk.le
  have hq' := mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℝ) |>.mpr hq) hl.le
  apply hne
  apply uniq
  · by_contra e
    linarith only [eq,hq',mul_lt_mul_of_pos_left (Int.cast_lt.mpr (hp.lt_of_ne (Ne.symm e))) hk]
  by_contra e
  linarith only [eq,hp',mul_lt_mul_of_pos_left (Int.cast_lt.mpr (hq.lt_of_ne e)) hl]

end Ridge38

end Oda.Concrete.Smooth
