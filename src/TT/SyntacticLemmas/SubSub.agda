module TT.SyntacticLemmas.SubSub where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma
open import TT.SyntacticLemmas.NxtSub
open import TT.SyntacticLemmas.WknSub

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ) → Data (Γ , T)

  info : GenericLemmaInfo Data
  info .lhs (mk σ T u) = sub u ⨟ σ ⨟ end
  info .rhs (mk σ T u) = σ , T ⨟ sub (u [ σ ]) ⨟ end

  info .case-Γ-𝟙 Γ (mk σ T u) =
    refl
  info .case-z-𝟙 Γ A (mk σ T u) =
    refl
  info .case-s-𝟙 Γ A (mk σ T u) v =
    begin
      v [ σ ]
    ≅⟨ wkn-sub-var⊎trm (v [ σ ]) _ _ _ ⟨
      v [ σ ] [ wkn (A [ σ ]) ] [ sub (u [ σ ]) ]
    ∎
  info .case-s-te
               Γ (mk σ T u) Δ A v te
               hrec-Δ hrec-A hrec-v =
    begin
      v [ tele te (sub u) ]
        [ wkn (A [ tele te (sub u) ]) ]
        [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
    ≅⟨ nxt-sub-var⊎trm (v [ tele te (sub u) ]) _ _ _ ⟩
      v [ tele te (sub u) ]
        [ tele (te [ sub u ]) σ ]
        [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
    ≅⟨ ≅-ops-var⊎trm hrec-Δ hrec-v (≅-ops-wkn hrec-Δ hrec-A) ⟩
      v [ tele te (σ , T) ]
        [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
        [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
    ≅⟨ nxt-sub-var⊎trm (v [ tele te (σ , T) ]) _ _ _ ⟨
      v [ tele te (σ , T) ]
        [ wkn (A [ tele te (σ , T) ]) ]
        [ tele (te [ σ , T ]) (sub (u [ σ ])) , A [ tele te (σ , T) ] ]
    ∎

  module Lemmas = MkGenericLemmas Data info

sub-sub-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ Δ [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-sub-ctx Δ σ T u = Lemmas.generic-lemma-ctx (mk σ T u) Δ

sub-sub-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ v [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-sub-var v σ T u = Lemmas.generic-lemma-var (mk σ T u) v

sub-sub-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-sub-typ A σ T u = Lemmas.generic-lemma-typ (mk σ T u) A

sub-sub-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ t [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-sub-trm t σ T u = Lemmas.generic-lemma-trm (mk σ T u) t

sub-sub-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (σ : Ops Sub Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]
  ≅ x [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
sub-sub-var⊎trm x σ T u = Lemmas.generic-lemma-var⊎trm (mk σ T u) x
