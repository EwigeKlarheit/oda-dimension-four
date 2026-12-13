import K56

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
theorem chart_int (M : S.Board v i j h k) {p : R4} {m n : ℤ}
    (hp : S.Faced i j t r p) (hh : (bank S h).r p=m) (hk : (bank S k).r p=n) :
    ∃ y : L4, p=embed y := by
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := M.site t r m n
  have aux (k : I) {c : ℤ} (he : (bank S k).r p=c) (ha : S.sl k x = c) :
      S.normal k (p-embed x)=0 := by
    rw [bank_real,← ha,sl,Int.cast_sub] at he
    rw [map_sub,normal,extend_at]
    unfold normal at he; linarith
  have hd : p-embed x ∈ Board.axis S i j :=
    (Board.mem_axis _ _ _ _).mpr ⟨aux i hp.1 h₁,aux j hp.2.1 h₂⟩
  refine ⟨x,sub_eq_zero.mp ?_⟩
  rw [M.coords hd,aux h hh h₃,aux k hk h₄];simp

end Board
namespace Board
variable (M : S.Board v i j h k)
include M

theorem real_slope {p : R4} (hp : S.Faced i j 1 2 p) (hx : x∈S.plank i j 1 2)
    (hl : ∀ y∈S.plank i j 1 2, (S.sl h y-S.sl h x)*a = S.sl k y-S.sl k x) :
    ((bank S h).r p-S.sl h x)*a = (bank S k).r p-S.sl k x := by
  let f := (a:ℝ) • S.normal h - S.normal k
  have he (y) (hy : y∈S.plank i j 1 2) : f (embed y) = f (embed x) := by
    have hh : ((S.sl h y:ℝ)-S.sl h x)*a = (S.sl k y:ℝ)-S.sl k x := by exact_mod_cast hl y hy
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,normal,extend_at]
    unfold sl at hh;push_cast at hh;linarith only [hh]
  obtain ⟨y,hy,h₁⟩ := M.rail_top hp ⟨x,hx⟩ f
  obtain ⟨u,hu,h₂⟩ := M.rail_top hp ⟨x,hx⟩ (-f)
  rw [he _ hy] at h₁
  rw [LinearMap.neg_apply,LinearMap.neg_apply,he _ hu] at h₂
  have hh : f p=f (embed x) := h₁.antisymm (neg_le_neg_iff.mp h₂)
  simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,normal,extend_at] at hh
  rw [bank_real,bank_real,normal,normal];unfold sl;push_cast;linarith only [hh]

theorem tilt_forced (A : S.Tight z i j h m x) (a : ℤ)
    (hl : ∀ y∈S.plank i j 1 2, (S.sl h y-S.sl h x)*a = S.sl k y-S.sl k x) :
    False := by
  obtain ⟨p,hp,hn,he⟩ := A.check.face
  have hh := M.real_slope hp A.real hl
  let n := (S.D z h-m-S.sl h x)*a + S.sl k x
  have hk : (bank S k).r p=(n:ℝ) := by
    rw [he] at hh;unfold n;push_cast at hh ⊢;linarith only [hh]
  obtain ⟨y,hy⟩ := M.chart_int hp he hk
  exact hn y hy

end Board

end Oda.Concrete.Smooth

