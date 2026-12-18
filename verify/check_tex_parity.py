#!/usr/bin/env python3
"""
Automated parity audit of paper/main.tex against verify/manifest.json and
verify/hp_summary.json. Parses real table cells in Table 1 (tab:invariants)
and Appendix Table 3 (tab:bernstein), checks branding/dash hygiene, and
verifies exact numerical parity.
"""
import json
import pathlib
import re
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
TEX = (REPO / "paper" / "main.tex").read_text(encoding="utf-8")
MANIFEST = json.loads((REPO / "verify" / "manifest.json").read_text(encoding="utf-8"))
HP = json.loads((REPO / "verify" / "hp_summary.json").read_text(encoding="utf-8"))


def check_hygiene() -> None:
    # 1. Canonical author branding: zero accented i in Lluis
    assert "Lluís" not in TEX, "Found accented Lluís in main.tex"
    assert r"Llu\'is" not in TEX, "Found LaTeX accented Llu\\'is in main.tex"
    assert "Lluis Eriksson" in TEX, "Missing canonical author Lluis Eriksson"

    # 2. Zero double/triple hyphens or Unicode dashes outside verbatim/commands
    # Strip verbatim blocks before dash check
    no_verb = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", TEX, flags=re.S)
    for bad in ["--", "---", "\u2013", "\u2014"]:
        assert bad not in no_verb, f"Forbidden dash {bad!r} found in paper/main.tex"

    # 3. Single documentclass check
    assert TEX.count(r"\documentclass") == 1


def parse_table1() -> None:
    m = re.search(r"\\label\{tab:invariants\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", TEX, re.S)
    assert m, "Could not locate tab:invariants"
    body = m.group(1)

    ver_map = {(r["n"], r["c"]): r for r in MANIFEST["finite_grids"]["veronese_notable"]}
    seg_map = {(r["m"], r["n"]): r for r in MANIFEST["finite_grids"]["segre_notable"]}

    rows_checked = 0
    for line in body.splitlines():
        line = line.strip()
        if not line or line.startswith(r"\midrule") or line.startswith("%"):
            continue
        assert r"\\" in line, f"Unexpected Table 1 line: {line}"
        row_str = line.split(r"\\")[0]
        cells = [c.strip().replace("$", "") for c in row_str.split("&")]
        assert len(cells) == 12, f"Expected 12 cells in Table 1 row, got {len(cells)}: {cells}"

        # Left side: Veronese
        mv = re.fullmatch(r"\((\d+),(\d+)\)", cells[0])
        assert mv, f"Bad Veronese pair cell: {cells[0]}"
        vn, vc = int(mv.group(1)), int(mv.group(2))
        assert (vn, vc) in ver_map, f"Veronese pair {(vn, vc)} not in manifest"
        vr = ver_map[(vn, vc)]
        assert int(cells[1]) == (vn - 3) * (vc - 1), f"Hyperbola mismatch at Ver({vn},{vc})"
        assert int(cells[2]) == vr["C"], f"C mismatch at Ver({vn},{vc})"
        assert int(cells[3]) == vr["h_at_minus1"], f"h(-1) mismatch at Ver({vn},{vc})"
        if cells[4] == "none":
            assert vr["N0"] is None
        else:
            assert int(cells[4]) == vr["N0"], f"N0 mismatch at Ver({vn},{vc})"

        # Right side: Segre
        ms = re.fullmatch(r"\((\d+),(\d+)\)", cells[6])
        assert ms, f"Bad Segre pair cell: {cells[6]}"
        sm, sn = int(ms.group(1)), int(ms.group(2))
        assert (sm, sn) in seg_map, f"Segre pair {(sm, sn)} not in manifest"
        sr = seg_map[(sm, sn)]
        assert int(cells[7]) == (sm - 2) * (sn - 3), f"Hyperbola mismatch at Seg({sm},{sn})"
        assert int(cells[8]) == sr["C"], f"C mismatch at Seg({sm},{sn})"
        assert int(cells[9]) == sr["h_at_minus1"], f"h(-1) mismatch at Seg({sm},{sn})"
        if cells[10] == "none":
            assert sr["N0"] is None
        else:
            assert int(cells[10]) == sr["N0"], f"N0 mismatch at Seg({sm},{sn})"

        rows_checked += 1

    assert rows_checked == 16, f"Expected 16 rows in Table 1, checked {rows_checked}"
    print(f"TABLE1_PARITY_OK ({rows_checked} rows, 32 pairs verified)")


def parse_bernstein_table() -> None:
    m = re.search(r"\\label\{tab:bernstein\}.*?\\midrule(.*?)\\bottomrule", TEX, re.S)
    assert m, "Could not locate tab:bernstein"
    body = m.group(1)
    ut = MANIFEST["segre_bernstein"]["upper_triangle_28"]

    entries_checked = 0
    for line in body.splitlines():
        line = line.strip()
        if not line or not line.startswith("$"):
            continue
        row_str = re.sub(r"\\\\(\[\d+pt\])?", "", line)
        cells = [c.strip() for c in row_str.split("&")]
        assert len(cells) == 8, f"Expected 8 cells in Bernstein table row: {cells}"
        i = int(cells[0].replace("$", "").strip())
        for j in range(i, 7):
            cell = cells[j + 1]
            mf = re.fullmatch(r"\$\\frac\{(\d+)\}\{(\d+)\}\$", cell)
            assert mf, f"Bad fraction cell at ({i},{j}): {cell}"
            got = f"{mf.group(1)}/{mf.group(2)}"
            expected = ut[f"{i},{j}"]
            assert got == expected, f"Bernstein mismatch at ({i},{j}): {got} != {expected}"
            entries_checked += 1

    assert entries_checked == 28, f"Expected 28 Bernstein entries, checked {entries_checked}"
    print(f"BERNSTEIN_TABLE_PARITY_OK ({entries_checked}/28 entries verified)")


def check_key_constants() -> None:
    # Verify key numbers in prose/captions match manifest & hp_summary
    assert "14999390784" in TEX
    assert "2613272544" in TEX
    assert "461/2646" in TEX or r"\frac{461}{2646}" in TEX
    assert "-1.5994" in TEX
    assert str(HP["veronese_checked"]) in TEX
    assert str(HP["segre_checked"]) in TEX
    assert "0.22884" in TEX
    assert "0.644" in TEX
    assert "0.6354" in TEX
    assert "3.8819" in TEX
    # Check caption t_* and h_{6,7}(-t_*) values directly from 50-digit mpmath!
    import mpmath as mp
    mp.mp.dps = 50
    u = mp.sin(2 * mp.pi / 6) / mp.sin(mp.pi / 7 + 2 * mp.pi / 6)
    t_star = u ** 7
    h67 = [1, 786, 6891, 7872, 1251, 6]
    val = mp.mpf(0)
    for j in range(len(h67) - 1, -1, -1):
        val = val * (-t_star) + h67[j]
    t_str = f"{float(t_star):.4f}"
    print(f"VER_6_7_PHASE_POINT: t_*={t_str}, h_67(-t_*)={float(val):.4f}")
    assert t_str in TEX, f"Caption t_* mismatch: expected {t_str}"
    assert f"> {int(val)}" in TEX or f"{float(val):.1f}" in TEX, f"Caption h_67(-t_*) mismatch: val={float(val):.4f}"
    print("KEY_CONSTANTS_PARITY_OK")


def main() -> int:
    check_hygiene()
    parse_table1()
    parse_bernstein_table()
    check_key_constants()
    print("TEX_PARITY_ALL_PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
