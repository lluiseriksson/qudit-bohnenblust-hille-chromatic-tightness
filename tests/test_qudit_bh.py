"""AST-audited zero-float pytest suite for qudit Bohnenblust-Hille theorems."""

from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def _audit_zero_float_ast(file_path: pathlib.Path) -> None:
    """Assert zero float literals and zero '/' (ast.Div) operators in source AST."""
    tree = ast.parse(file_path.read_text(encoding="utf-8"), filename=str(file_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(
                f"Forbidden float literal {node.value!r} at {file_path}:{node.lineno}"
            )
        if isinstance(node, ast.Div):
            raise AssertionError(
                f"Forbidden '/' (ast.Div) operator at {file_path}:{getattr(node, 'lineno', '?')}"
            )


def test_zero_float_ast_audit() -> None:
    _audit_zero_float_ast(ROOT.joinpath("scripts", "verify_zero_float.py"))
    _audit_zero_float_ast(pathlib.Path(__file__).resolve())


def test_theorem1_basis_equivalence() -> None:
    res = vzf.verify_theorem1_basis_equivalence()
    for K in (2, 3, 4):
        assert res[f"K={K}"]["unitary_T"] is True
        assert res[f"K={K}"]["sharp_householder"] is True


def test_theorem2_gell_mann_chromatic() -> None:
    res = vzf.verify_theorem2_gell_mann_chromatic()
    assert res["K=2"]["m_K"] == 2
    assert res["K=3"]["m_K"] == 6
    assert res["K=4"]["m_K"] == 6
    assert res["K=5"]["m_K"] == 10
    assert res["K=6"]["m_K"] == 10
    assert res["dominance_K2_to_K12"] is True


def test_theorem3_hw_mub_and_dedekind_psi() -> None:
    res = vzf.verify_theorem3_hw_mub_and_dedekind_psi()
    assert res["prime_K3_MUB_exact"] is True
    tbl = res["composite_table"]
    assert tbl[4]["psi_K"] == 6
    assert tbl[6]["psi_K"] == 12
    assert tbl[8]["psi_K"] == 12
    assert tbl[9]["psi_K"] == 12
    assert tbl[10]["psi_K"] == 18
    assert tbl[12]["psi_K"] == 24
    assert tbl[30]["psi_K"] == 72


def test_theorem4_complex_hadamard_walk() -> None:
    res = vzf.verify_theorem4_complex_hadamard_walk()
    assert res["flattening_lemma_K2_to_K6"] is True
    assert res["U22_and_S22_dense_exact"]["N_2_2"] == 8
    assert res["U22_and_S22_dense_exact"]["parseval"] == "1"
    assert res["U22_and_S22_dense_exact"]["influence"] == "7/4"
    assert res["dilation_K2_to_K5_and_disjoint_K3_to_K20"] is True


def test_theorem5_saturation_and_separation() -> None:
    res = vzf.verify_theorem5_saturation_and_separation()
    assert res["bell_duality_exact"] is True
    assert res["E_involution_exact"] is True
    assert res["H3_rot_spectrum"] == {3: 4, -3: 4}
    assert res["ratio_strictly_above_21_10"] is True
