import P64

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

def upper (A : Set L4) (H : L4 →+ ℤ) (w : L4) := {x∈A | H w<H x}

def ray (H : L4 →+ ℤ) (w : L4) (F : Tone) (x : L4) :=
  (F x-F w)/(count H w x:ℝ)

def Wins (A : Set L4) (H : L4 →+ ℤ) (w : L4) (F : Tone) (x : L4) :=
  x∈upper A H w ∧ ∀ y∈upper A H w,ray H w F y ≤ ray H w F x

def blade (H J : L4 →+ ℤ) (w y : L4) :=
  count H w y • J - count J w y • H

theorem blade_at (H J : L4 →+ ℤ) (w y x : L4) :
    count (blade H J w y) w x = det H J w x y := by
  simp only [count,det,blade,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id]
  ring

theorem Wins.blade (M : Pit A H P Q w) (D : Wins A H w (asTone J) y)
    (k l : ℤ) (hk : 0≤k) (hl : 0≤l) (he : ∀x,J x= -k*P x+l*Q x) :
    ∀ x∈A, blade H J w y x ≤ blade H J w y w := by
  intro x hx
  apply sub_nonpos.mp
  change count (Ridge38.blade H J w y) w x ≤ 0
  rw [blade_at]
  rcases lt_trichotomy (H x) (H w) with hz|hz|hz
  · obtain ⟨a,b,_⟩ := M.cross _ hx hz _ D.1.1 D.1.2
    have h₁ := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) a.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hl b.le
    unfold det count at h₁ h₂ ⊢
    rw [he,he,he]
    linarith only [h₁,h₂]
  · obtain ⟨a,b,_⟩ := M.flat _ hx hz
    have h₁ := mul_le_mul_of_nonpos_left a (neg_nonpos.mpr hk)
    have h₂ := mul_le_mul_of_nonneg_left b hl
    have h : J x≤J w := by rw [he,he];exact add_le_add h₁ h₂
    unfold det
    have e : count H w x=0 := sub_eq_zero.mpr hz
    rw [e,zero_mul,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr D.1.2.le) (sub_nonpos.mpr h)
  have hx' : (0:ℝ)<count H w x := Int.cast_pos.mpr (sub_pos.mpr hz)
  have hy' : (0:ℝ)<count H w y := Int.cast_pos.mpr (sub_pos.mpr D.1.2)
  have ho := (div_le_div_iff₀ hx' hy').mp (D.2 _ ⟨hx,hz⟩)
  rw [asTone_at,asTone_at,asTone_at] at ho
  have e : count J w x * count H w y ≤ count J w y * count H w x := by
    unfold count;unfold count at ho;exact_mod_cast ho
  unfold det
  linarith only [e]

theorem winner (h : A.Finite) (pos : (upper A H w).Nonempty) (F : Tone) :
    ∃ x, Wins A H w F x := by
  have f : (upper A H w).Finite := h.subset (fun _ h=>h.1)
  obtain ⟨x,hx,he⟩ := f.toFinset.exists_max_image (ray H w F) (f.toFinset_nonempty.mpr pos)
  exact ⟨x,f.mem_toFinset.mp hx,fun y hy=>he _ (f.mem_toFinset.mpr hy)⟩

end Ridge38

end Oda.Concrete.Smooth
