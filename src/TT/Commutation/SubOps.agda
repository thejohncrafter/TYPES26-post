module TT.Commutation.SubOps where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.Commutation.GenericLemma
open import TT.Commutation.SubWkn
open import TT.Commutation.SubSub
open import TT.Commutation.SubRew

sub-ops-ctx
  : {knd : OpKnd}
  → (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → Δ [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ Δ [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-ops-ctx {Wkn} = sub-wkn-ctx
sub-ops-ctx {Sub} = sub-sub-ctx
sub-ops-ctx {Rew} = sub-rew-ctx

sub-ops-typ
  : {knd : OpKnd}
  → {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → A [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ A [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-ops-typ {Wkn} = sub-wkn-typ
sub-ops-typ {Sub} = sub-sub-typ
sub-ops-typ {Rew} = sub-rew-typ

sub-ops-trm
  : {knd : OpKnd}
  → {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ) (u : Trm Γ)
  → (te : Telescope (Γ , T) Δ)
  → t [ sub u   ⧺ te ] [ σ ⧺ (te [ sub u ]) ]
  ≅ t [ (σ , T) ⧺ te ] [ sub (u [ σ ]) ⧺ (te [ σ , T ]) ]
sub-ops-trm {Wkn} = sub-wkn-trm
sub-ops-trm {Sub} = sub-sub-trm
sub-ops-trm {Rew} = sub-rew-trm
