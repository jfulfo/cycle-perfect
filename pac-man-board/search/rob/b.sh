# version B (byte always 1B): waiting replayer at coin 757-766, the inputs it gives are kept as a fixed file for coin 762
export DIP=C9 PMWAIT=0; G=movies/safe_C9_3337680_coin726.mov
OUT=rob/f/B762.mov ./fast/syn3 $G 1 1 C9 762; OUT=rob/f/B768.mov ./fast/syn3 $G 1 1 C9 768; for L in 3 5 6; do ./fast/ans rob/f/B762.mov 1 1 C9 $L; done; for k in 757 758 759 760 761 763 764 765; do ./fast/syn3 $G 1 1 C9 $k; done
for k in 722 723 724 725 727 728 729; do ./fast/syn3 $G 0 1 C9 $k; done
