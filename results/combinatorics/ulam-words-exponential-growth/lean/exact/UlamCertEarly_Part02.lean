import UlamTable

namespace OSP.UlamExact
private def t_e00 : Table := #[1717855834,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_0 : checkRows (rep 0 ++ branch 0 false) t_e00 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_4 : checkRows (rep 0 ++ branch 0 false) t_e00 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_8 : checkRows (rep 0 ++ branch 0 false) t_e00 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_12 : checkRows (rep 0 ++ branch 0 false) t_e00 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_16 : checkRows (rep 0 ++ branch 0 false) t_e00 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_20 : checkRows (rep 0 ++ branch 0 false) t_e00 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_24 : checkRows (rep 0 ++ branch 0 false) t_e00 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_28 : checkRows (rep 0 ++ branch 0 false) t_e00 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_e00_32 : checkRows (rep 0 ++ branch 0 false) t_e00 32 33=true := by decide +kernel
private theorem rows_e00 : checkRows (rep 0 ++ branch 0 false) t_e00 0 ((rep 0 ++ branch 0 false).length+1)=true :=
  (join_rows (by decide) (by decide) rows_e00_0 (join_rows (by decide) (by decide) rows_e00_4 (join_rows (by decide) (by decide) rows_e00_8 (join_rows (by decide) (by decide) rows_e00_12 (join_rows (by decide) (by decide) rows_e00_16 (join_rows (by decide) (by decide) rows_e00_20 (join_rows (by decide) (by decide) rows_e00_24 (join_rows (by decide) (by decide) rows_e00_28 rows_e00_32))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_e00 : checkSafe (rep 0 ++ branch 0 false) t_e00 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e00_0 : checkPrefRange (rep 0 ++ branch 0 false) t_e00 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e00_8 : checkPrefRange (rep 0 ++ branch 0 false) t_e00 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e00_16 : checkPrefRange (rep 0 ++ branch 0 false) t_e00 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e00_24 : checkPrefRange (rep 0 ++ branch 0 false) t_e00 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_e00_32 : checkPrefRange (rep 0 ++ branch 0 false) t_e00 32 33=true := by decide +kernel
private theorem pref_e00 : checkPrefixes (rep 0 ++ branch 0 false) t_e00 = true := (join_pref (by decide) (by decide) pre_e00_0 (join_pref (by decide) (by decide) pre_e00_8 (join_pref (by decide) (by decide) pre_e00_16 (join_pref (by decide) (by decide) pre_e00_24 pre_e00_32))))
def cert_e00 : Certified (rep 0 ++ branch 0 false) := ⟨t_e00,rows_e00,safe_e00,pref_e00⟩
end OSP.UlamExact
