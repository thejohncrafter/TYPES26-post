module TT.Commutation.SubWkn where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.Commutation.GenericLemma
open import TT.Commutation.NxtWkn

private
  data Data : (Γ : Ctx) → Set where
    mk : {Γ : Ctx} (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ) → Data (Γ , T)

  info : GenericLemmaInfo Data
  info .lhs (mk σ T u) = sub u ⨟ σ ⨟ end
  info .rhs (mk σ T u) = σ , T ⨟ sub (u [ σ ]) ⨟ end

  info .case-Γ-𝟙 Γ (mk σ T u) =
    refl
  info .case-z-𝟙 Γ A (mk σ T u) =
    refl
  info .case-s-𝟙 Γ A (mk σ T u) v =
    refl
  info .case-s-te
               Γ (mk σ T u) Δ A v te
               hrec-Δ hrec-A hrec-v =
    begin
      v [ sub u ⧺ te ]
        [ wkn (A [ sub u ⧺ te ]) ]
        [ σ ⧺ (te [ sub u ]) , A [ sub u ⧺ te ] ]
    ≅⟨ nxt-wkn-var⊎trm (v [ sub u ⧺ te ]) _ _ _ ⟩
      v [ sub u ⧺ te ]
        [ σ ⧺ (te [ sub u ]) ]
        [ wkn (A [ sub u ⧺ te ] [ σ ⧺ (te [ sub u ]) ]) ]
    ≅⟨ ≅-ops-var⊎trm hrec-Δ hrec-v (≅-ops-wkn hrec-Δ hrec-A) ⟩
      v [ (σ , T) ⧺ te ]
        [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
        [ wkn (A [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]) ]
    ∎

  module Lemmas = MkGenericLemmas Data info

sub-wkn-ctx
  : (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ Δ [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-wkn-ctx Δ σ T u = Lemmas.generic-lemma-ctx (mk σ T u) Δ

sub-wkn-var
  : {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → v [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ v [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-wkn-var v σ T u = Lemmas.generic-lemma-var (mk σ T u) v

sub-wkn-typ
  : {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ A [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-wkn-typ A σ T u = Lemmas.generic-lemma-typ (mk σ T u) A

sub-wkn-trm
  : {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ t [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-wkn-trm t σ T u = Lemmas.generic-lemma-trm (mk σ T u) t

sub-wkn-var⊎trm
  : {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (σ : Ops Wkn Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → x [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ x [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-wkn-var⊎trm x σ T u = Lemmas.generic-lemma-var⊎trm (mk σ T u) x
