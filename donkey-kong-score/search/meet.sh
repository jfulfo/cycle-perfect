# meet.sh LAP TARGET OUT PARFILE THREADS SEED MINUTES : closing search at the end of a finished lap; PARFILE holds "E PRE" as written by lap.sh
set -- "$1" "$2" "$3" $(cat "$4") "$5" "$6" "$7"
PRE=$5 POOL=${POOL:-20000} CAP=${CAP:-4000} bin/f_close close "$1" "$4" "$2" "$3" "$6" "$7" "$8"
